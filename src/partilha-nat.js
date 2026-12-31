'use strict';
// Travessia de NAT: modo Estrito (nenhum NAT/UPnP/DCUtR; só túneis) vs Direto (UPnP → NAT-PMP/PCP → hole punching).
const dgram = require('dgram');
const net = require('net');
const http = require('http');
const os = require('os');
const crypto = require('crypto');
const { execFile } = require('child_process');

const MODO_ESTRITO = 'estrito';
const MODO_DIRETO = 'direto';

function normalizarModoPrivacidade(v) {
  return String(v || '').toLowerCase() === MODO_DIRETO ? MODO_DIRETO : MODO_ESTRITO;
}
function cadeiaFallback(modo) {
  if (normalizarModoPrivacidade(modo) === MODO_ESTRITO) {
    return ['i2p', 'tor-onion-v3', 'libp2p-circuit-relay-v2', 'socks5-local'];
  }
  return ['upnp', 'nat-pmp-pcp', 'hole-punching-autonat-dcutr'];
}
function ipv4Mapped(ip) {
  const b = Buffer.alloc(16);
  const m = String(ip || '').match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);
  if (!m) return b;
  b[10] = 0xff; b[11] = 0xff;
  b[12] = Number(m[1]); b[13] = Number(m[2]); b[14] = Number(m[3]); b[15] = Number(m[4]);
  return b;
}
function ipDeMapped(buf) {
  if (!buf || buf.length < 16) return '';
  if (buf.subarray(0, 10).every((x) => x === 0) && buf[10] === 0xff && buf[11] === 0xff) {
    return `${buf[12]}.${buf[13]}.${buf[14]}.${buf[15]}`;
  }
  return '';
}

// ---------- NAT-PMP (RFC 6886) ----------
function montarNatPmpMap({ protocolo = 'TCP', portaInterna, portaExterna, tempoVida = 3600 }) {
  const op = String(protocolo).toUpperCase() === 'UDP' ? 1 : 2;
  const b = Buffer.alloc(12);
  b[0] = 0; // versão 0
  b[1] = op;
  b.writeUInt16BE(portaInterna & 0xffff, 4);
  b.writeUInt16BE((portaExterna || portaInterna) & 0xffff, 6);
  b.writeUInt32BE(tempoVida >>> 0, 8);
  return b;
}
function parseNatPmpResp(buf, protocolo = 'TCP') {
  if (!Buffer.isBuffer(buf) || buf.length < 16) return { ok: false, resultado: -1, erro: 'resposta curta' };
  const op = String(protocolo).toUpperCase() === 'UDP' ? 1 : 2;
  if (buf[0] !== 0 || buf[1] !== (0x80 | op)) return { ok: false, resultado: -2, erro: 'cabeçalho NAT-PMP inválido' };
  const resultado = buf.readUInt16BE(2);
  const erros = { 1: 'versão não suportada', 2: 'não autorizado', 3: 'falha de rede', 4: 'sem recursos', 5: 'operação não suportada' };
  if (resultado !== 0) return { ok: false, resultado, erro: erros[resultado] || `resultado ${resultado}` };
  return {
    ok: true,
    resultado: 0,
    portaInterna: buf.readUInt16BE(8),
    portaExterna: buf.readUInt16BE(10),
    tempoVida: buf.readUInt32BE(12),
  };
}

// ---------- PCP (RFC 6887) ----------
const PCP_OP_MAP = 1;
function montarPcpMap({ protocolo = 'TCP', ipCliente = '0.0.0.0', portaInterna, portaExterna, nonce, tempoVida = 3600 }) {
  const b = Buffer.alloc(60);
  b[0] = 2;
  b[1] = PCP_OP_MAP;
  b.writeUInt32BE(tempoVida >>> 0, 4);
  ipv4Mapped(ipCliente).copy(b, 8);
  const n = nonce && nonce.length >= 12 ? nonce : crypto.randomBytes(12);
  Buffer.from(n).copy(b, 24, 0, 12);
  b[36] = String(protocolo).toUpperCase() === 'UDP' ? 17 : 6;
  b.writeUInt16BE(portaInterna & 0xffff, 40);
  b.writeUInt16BE((portaExterna || portaInterna) & 0xffff, 42);
  // sugestão de IP externo: ::ffff:0.0.0.0 (sem preferência)
  b[44 + 10] = 0xff; b[44 + 11] = 0xff;
  return b;
}
function parsePcpMapResp(buf, nonceEsperado) {
  if (!Buffer.isBuffer(buf) || buf.length < 60) return { ok: false, resultado: -1, erro: 'resposta curta' };
  if (buf[0] !== 2 || buf[1] !== (0x80 | PCP_OP_MAP)) return { ok: false, resultado: -2, erro: 'cabeçalho PCP inválido' };
  const resultado = buf[3];
  const erros = {
    1: 'versão não suportada', 2: 'não autorizado', 3: 'requisição malformada', 4: 'opcode não suportado',
    7: 'falha de rede', 8: 'sem recursos', 9: 'protocolo não suportado', 12: 'endereço do cliente divergente',
  };
  if (resultado !== 0) return { ok: false, resultado, erro: erros[resultado] || `resultado PCP ${resultado}` };
  if (nonceEsperado && !buf.subarray(24, 36).equals(Buffer.from(nonceEsperado).subarray(0, 12))) {
    return { ok: false, resultado: -3, erro: 'nonce PCP não confere' };
  }
  return {
    ok: true,
    resultado: 0,
    tempoVida: buf.readUInt32BE(4),
    portaInterna: buf.readUInt16BE(40),
    portaExterna: buf.readUInt16BE(42),
    ipExterno: ipDeMapped(buf.subarray(44, 60)),
  };
}

// ---------- Rede local / gateway ----------
function obterIpLocal(gateway) {
  return new Promise((resolve) => {
    try {
      const s = dgram.createSocket('udp4');
      const t = setTimeout(() => { try { s.close(); } catch {} resolve('127.0.0.1'); }, 1000);
      s.connect(53, gateway || '8.8.8.8', () => {
        clearTimeout(t);
        let ip = '127.0.0.1';
        try { ip = s.address().address || ip; } catch {}
        try { s.close(); } catch {}
        resolve(ip);
      });
      s.on('error', () => { clearTimeout(t); try { s.close(); } catch {} resolve('127.0.0.1'); });
    } catch { resolve('127.0.0.1'); }
  });
}
function obterGatewayPadrao() {
  return new Promise((resolve) => {
    if (process.platform !== 'win32') return resolve(null);
    execFile('route', ['print', '-4', '0.0.0.0'], { windowsHide: true, timeout: 4000 }, (err, stdout) => {
      if (err || !stdout) return resolve(null);
      const linhas = String(stdout).split(/\r?\n/);
      for (const l of linhas) {
        const m = l.trim().match(/^0\.0\.0\.0\s+0\.0\.0\.0\s+(\d{1,3}(?:\.\d{1,3}){3})\s+/);
        if (m && m[1] !== '0.0.0.0') return resolve(m[1]);
      }
      resolve(null);
    });
  });
}
function udpReqResp({ host, port, payload, timeoutMs = 2000, signal }) {
  return new Promise((resolve) => {
    let fim = false;
    const s = dgram.createSocket('udp4');
    const encerrar = (val) => {
      if (fim) return;
      fim = true;
      clearTimeout(t);
      if (signal && onAbort) signal.removeEventListener('abort', onAbort);
      try { s.close(); } catch {}
      resolve(val);
    };
    const onAbort = () => encerrar(null);
    const t = setTimeout(() => encerrar(null), timeoutMs);
    if (signal) {
      if (signal.aborted) return encerrar(null);
      signal.addEventListener('abort', onAbort, { once: true });
    }
    s.once('message', (msg) => encerrar(msg));
    s.once('error', () => encerrar(null));
    s.send(payload, port, host, (err) => { if (err) encerrar(null); });
  });
}

// ---------- UPnP IGD ----------
function decodificarXmlBasico(s) {
  return String(s || '').replace(/&amp;/g, '&').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"');
}
function extrairGatewayUpnp(xml, locationUrl) {
  const txt = String(xml || '');
  const urlBaseM = txt.match(/<URLBase>\s*([^<]+)\s*<\/URLBase>/i);
  const base = urlBaseM ? decodificarXmlBasico(urlBaseM[1].trim()) : locationUrl;
  const blocos = txt.match(/<service>[\s\S]*?<\/service>/gi) || [];
  for (const bloco of blocos) {
    const tipoM = bloco.match(/<serviceType>\s*([^<]+)\s*<\/serviceType>/i);
    const ctrlM = bloco.match(/<controlURL>\s*([^<]+)\s*<\/controlURL>/i);
    if (!tipoM || !ctrlM) continue;
    const tipo = decodificarXmlBasico(tipoM[1].trim());
    if (!/WANIPConnection|WANPPPConnection/i.test(tipo)) continue;
    let controlUrl;
    try { controlUrl = new URL(decodificarXmlBasico(ctrlM[1].trim()), base).toString(); } catch { continue; }
    return { serviceType: tipo, controlUrl };
  }
  return null;
}
function httpGetTexto(url, timeoutMs = 2500, signal) {
  return new Promise((resolve) => {
    let req;
    try {
      req = http.get(url, { timeout: timeoutMs }, (res) => {
        const cs = [];
        res.on('data', (c) => { if (cs.length < 64) cs.push(c); });
        res.on('end', () => resolve({ status: res.statusCode || 0, body: Buffer.concat(cs).toString('utf8') }));
      });
    } catch { return resolve(null); }
    const onAbort = () => { try { req.destroy(); } catch {} resolve(null); };
    if (signal) signal.addEventListener('abort', onAbort, { once: true });
    req.on('error', () => resolve(null));
    req.on('timeout', () => { try { req.destroy(); } catch {} resolve(null); });
  });
}
function ssdpDescobrirGateway({ timeoutMs = 2200, signal } = {}) {
  return new Promise((resolve) => {
    const s = dgram.createSocket({ type: 'udp4', reuseAddr: true });
    const locations = new Set();
    let fim = false;
    const encerrar = (val) => {
      if (fim) return;
      fim = true;
      clearTimeout(t);
      if (signal && onAbort) signal.removeEventListener('abort', onAbort);
      try { s.close(); } catch {}
      resolve(val);
    };
    const onAbort = () => encerrar(null);
    const t = setTimeout(() => encerrar([...locations]), timeoutMs);
    if (signal) {
      if (signal.aborted) return encerrar(null);
      signal.addEventListener('abort', onAbort, { once: true });
    }
    s.on('error', () => encerrar(null));
    s.on('message', (msg) => {
      const txt = msg.toString('utf8');
      const m = txt.match(/^LOCATION:\s*(http:\/\/[^\r\n]+)/im);
      if (m) locations.add(m[1].trim());
    });
    const msg = Buffer.from([
      'M-SEARCH * HTTP/1.1',
      'HOST: 239.255.255.250:1900',
      'MAN: "ssdp:discover"',
      'MX: 1',
      'ST: urn:schemas-upnp-org:device:InternetGatewayDevice:1',
      '', '',
    ].join('\r\n'));
    try {
      s.bind(0, () => {
        try {
          s.setMulticastTTL(2);
          s.send(msg, 1900, '239.255.255.250', () => {});
          s.send(msg, 1900, '239.255.255.250', () => {});
        } catch { encerrar(null); }
      });
    } catch { encerrar(null); }
  });
}
async function descobrirGatewayUpnp({ timeoutMs = 2200, signal } = {}) {
  const locations = await ssdpDescobrirGateway({ timeoutMs, signal });
  if (!locations || !locations.length) return null;
  for (const loc of locations) {
    const resp = await httpGetTexto(loc, 2500, signal);
    if (!resp || resp.status !== 200 || !resp.body) continue;
    const gw = extrairGatewayUpnp(resp.body, loc);
    if (gw) return { ...gw, location: loc };
  }
  return null;
}
function soapUpnp({ controlUrl, serviceType, acao, campos, timeoutMs = 3000, signal }) {
  return new Promise((resolve) => {
    const corpo = `<?xml version="1.0"?><s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:${acao} xmlns:u="${serviceType}">${campos}</u:${acao}></s:Body></s:Envelope>`;
    let u;
    try { u = new URL(controlUrl); } catch { return resolve({ ok: false, erro: 'controlURL inválido' }); }
    const req = http.request({
      hostname: u.hostname, port: u.port || 80, path: u.pathname + u.search, method: 'POST',
      headers: {
        'Content-Type': 'text/xml; charset="utf-8"',
        'Content-Length': Buffer.byteLength(corpo),
        SOAPAction: `"${serviceType}#${acao}"`,
      },
      timeout: timeoutMs,
    }, (res) => {
      const cs = [];
      res.on('data', (c) => cs.push(c));
      res.on('end', () => {
        const body = Buffer.concat(cs).toString('utf8');
        const ok = res.statusCode === 200;
        const err = ok ? '' : (body.match(/<errorDescription>([^<]*)<\/errorDescription>/i)?.[1] || `HTTP ${res.statusCode}`);
        resolve({ ok, status: res.statusCode, erro: err, body });
      });
    });
    let reqFim = false;
    const encerrar = (r) => { if (reqFim) return; reqFim = true; try { req.destroy(); } catch {} resolve(r); };
    const onAbort = () => encerrar({ ok: false, erro: 'cancelado' });
    if (signal) signal.addEventListener('abort', onAbort, { once: true });
    req.on('error', (e) => encerrar({ ok: false, erro: e.message }));
    req.on('timeout', () => encerrar({ ok: false, erro: 'tempo esgotado no UPnP' }));
    req.end(corpo);
  });
}
async function upnpMapear({ gateway, portaInterna, portaExterna, protocolo = 'TCP', ipInterno, descricao = 'TeleDisco MRM', tempoVida = 3600, timeoutMs = 3000, signal }) {
  if (!gateway || !gateway.controlUrl) return { ok: false, erro: 'gateway UPnP não encontrado' };
  let ip = ipInterno || '';
  if (!ip) {
    const gwPadrao = (await obterGatewayPadrao()) || '8.8.8.8';
    ip = await obterIpLocal(gwPadrao);
  }
  const campos = [
    '<NewRemoteHost></NewRemoteHost>',
    `<NewExternalPort>${portaExterna || portaInterna}</NewExternalPort>`,
    `<NewProtocol>${String(protocolo).toUpperCase() === 'UDP' ? 'UDP' : 'TCP'}</NewProtocol>`,
    `<NewInternalPort>${portaInterna}</NewInternalPort>`,
    `<NewInternalClient>${ip}</NewInternalClient>`,
    '<NewEnabled>1</NewEnabled>',
    `<NewPortMappingDescription>${descricao}</NewPortMappingDescription>`,
    `<NewLeaseDuration>${tempoVida}</NewLeaseDuration>`,
  ].join('');
  const r = await soapUpnp({ controlUrl: gateway.controlUrl, serviceType: gateway.serviceType, acao: 'AddPortMapping', campos, timeoutMs, signal });
  return r.ok ? { ok: true, portaExterna: portaExterna || portaInterna, protocolo, ipInterno: ip } : { ok: false, erro: r.erro };
}

async function tentarUpnp({ portaInterna, protocolo, cfg, log, signal }) {
  const t0 = Date.now();
  const gw = await descobrirGatewayUpnp({ timeoutMs: 2200, signal });
  if (!gw) return { etapa: 'upnp', ok: false, ms: Date.now() - t0, detalhe: 'nenhum roteador UPnP/IGD respondeu ao SSDP' };
  const r = await upnpMapear({ gateway: gw, portaInterna, portaExterna: portaInterna, protocolo, signal });
  return { etapa: 'upnp', ok: !!r.ok, ms: Date.now() - t0, detalhe: r.ok ? `porta ${r.portaExterna}/${protocolo} mapeada via ${gw.location}` : (r.erro || 'falha ao mapear') };
}

async function tentarNatPmpPcp({ portaInterna, protocolo, log, signal }) {
  const t0 = Date.now();
  const gw = await obterGatewayPadrao();
  if (!gw) return { etapa: 'nat-pmp-pcp', ok: false, ms: Date.now() - t0, detalhe: 'gateway padrão não identificado' };
  // NAT-PMP primeiro
  const req = montarNatPmpMap({ protocolo, portaInterna, portaExterna: portaInterna, tempoVida: 3600 });
  const resp = await udpReqResp({ host: gw, port: 5351, payload: req, timeoutMs: 1600, signal });
  if (resp) {
    const r = parseNatPmpResp(resp, protocolo);
    if (r.ok) {
      return { etapa: 'nat-pmp-pcp', ok: true, via: 'nat-pmp', ms: Date.now() - t0, detalhe: `NAT-PMP: porta externa ${r.portaExterna}/${protocolo} (vida ${r.tempoVida}s) em ${gw}` };
    }
    log && log(`NAT-PMP recusado por ${gw}: ${r.erro}`);
  }
  // PCP
  const ipLocal = await obterIpLocal(gw);
  const nonce = crypto.randomBytes(12);
  const reqPcp = montarPcpMap({ protocolo, ipCliente: ipLocal, portaInterna, portaExterna: portaInterna, nonce, tempoVida: 3600 });
  const respPcp = await udpReqResp({ host: gw, port: 5351, payload: reqPcp, timeoutMs: 1600, signal });
  if (respPcp) {
    const r = parsePcpMapResp(respPcp, nonce);
    if (r.ok) {
      return { etapa: 'nat-pmp-pcp', ok: true, via: 'pcp', ms: Date.now() - t0, detalhe: `PCP: porta externa ${r.portaExterna}/${protocolo} em ${gw}` };
    }
    log && log(`PCP recusado por ${gw}: ${r.erro}`);
  }
  return { etapa: 'nat-pmp-pcp', ok: false, ms: Date.now() - t0, detalhe: `sem resposta NAT-PMP/PCP do gateway ${gw} (porta UDP 5351)` };
}

/**
 * Executa a cadeia de NAT conforme o modo de privacidade.
 * Estrito: nunca toca UPnP/NAT-PMP/PCP/DCUtR/mDNS (retorna imediatamente com a cadeia de túneis).
 * Direto: UPnP → NAT-PMP/PCP → hole punching (flag para AutoNAT+DCUtR no libp2p), timeout curto por tentativa + logs.
 */
async function travessiaNAT({ modo, config, portaInterna = 0, protocolo = 'TCP', log, signal } = {}) {
  const m = normalizarModoPrivacidade(modo);
  const logs = [];
  const addLog = (etapa, ok, detalhe, ms = 0) => {
    const item = { etapa, ok, detalhe, ms, quando: Date.now() };
    logs.push(item);
    if (log) log(`[NAT/${m}] ${etapa}: ${ok ? 'OK' : 'falhou'} — ${detalhe}`);
  };
  if (m === MODO_ESTRITO) {
    addLog('estrito', true, 'UPnP, NAT-PMP/PCP, DCUtR/hole punching, mDNS externo e fallback direto desativados. Cadeia: I2P → Tor Onion v3 → libp2p relay-only → SOCKS5 local.');
    return {
      modo: m, upnp: false, natpmp: false, pcp: false, holePunching: false,
      externo: null, logs, sugerirEstrito: false, cadeia: cadeiaFallback(m),
    };
  }
  const cfg = config || {};
  const resultado = {
    modo: m, upnp: false, natpmp: false, pcp: false, holePunching: false,
    externo: null, logs, sugerirEstrito: false, cadeia: cadeiaFallback(m),
  };
  if (cfg.socksAtivo && cfg.socksForcarTcp !== false) {
    addLog('direto', false, 'Proxy SOCKS5 ativo com Forçar TCP: UDP bloqueado — UPnP/SSDP, NAT-PMP/PCP e hole punching desativados para não vazar IP.');
    return resultado;
  }
  const podeUpnp = cfg.natUpnp !== false;
  const podePmp = cfg.natPmp !== false;
  const podeHole = cfg.natHolePunch !== false;

  if (podeUpnp) {
    const r = await tentarUpnp({ portaInterna, protocolo, cfg, log, signal });
    addLog(r.etapa, r.ok, r.detalhe, r.ms);
    if (r.ok) resultado.upnp = true;
  } else {
    addLog('upnp', true, 'desativado nas configurações');
  }
  if (!resultado.upnp && podePmp) {
    const r = await tentarNatPmpPcp({ portaInterna, protocolo, log, signal });
    addLog(r.etapa, r.ok, r.detalhe, r.ms);
    if (r.ok) {
      resultado.natpmp = r.via === 'nat-pmp';
      resultado.pcp = r.via === 'pcp';
    }
  } else if (!podePmp) {
    addLog('nat-pmp-pcp', true, 'desativado nas configurações');
  }
  if (podeHole) {
    if (resultado.upnp || resultado.natpmp || resultado.pcp) {
      resultado.holePunching = true;
      addLog('hole-punching', true, 'AutoNAT + DCUtR habilitados como reserva (mapeamento de porta já ativo).');
    } else {
      resultado.holePunching = true;
      addLog('hole-punching', false, 'Sem mapeamento UPnP/NAT-PMP/PCP: tentando furo de NAT com AutoNAT + DCUtR (pode falhar em CGNAT).');
    }
  } else {
    addLog('hole-punching', true, 'desativado nas configurações');
  }
  if (!resultado.upnp && !resultado.natpmp && !resultado.pcp) {
    resultado.sugerirEstrito = true;
    addLog('cgnat', false, 'Nenhum mapeamento automático funcionou (provável CGNAT/roteador sem UPnP). Se a ligação direta falhar, mude para o modo Estrito (Ocultar IP).');
  }
  return resultado;
}

module.exports = {
  MODO_ESTRITO,
  MODO_DIRETO,
  normalizarModoPrivacidade,
  cadeiaFallback,
  ipv4Mapped,
  ipDeMapped,
  montarNatPmpMap,
  parseNatPmpResp,
  montarPcpMap,
  parsePcpMapResp,
  obterGatewayPadrao,
  obterIpLocal,
  extrairGatewayUpnp,
  ssdpDescobrirGateway,
  descobrirGatewayUpnp,
  upnpMapear,
  travessiaNAT,
};
