'use strict';
// Partilha P2P de arquivos e pastas com expiração, limite de downloads, PIN/senha,
// Link Direto Web (Cloudflare Quick Tunnel + Rede Local + Streaming ZIP), Passe TeleDisco (.tdshare offline do remetente),
// e novos transportes: libp2p, IPFS, DHT/P2P, Torrent E2EE, ZeroNet, I2P — com E2EE obrigatória, chunks 4/8/16 MB e retomada.
const http = require('http');
const https = require('https');
const net = require('net');
const dns = require('dns');
const fs = require('fs');
const path = require('path');
const os = require('os');
const zlib = require('zlib');
const crypto = require('crypto');
const { spawn } = require('child_process');
const { norm, keyOf, baseOf } = require('./index-store');
const { validarChave, criarTransformCripto } = require('./cripto');
const { PART_SIZE } = require('./webdav');
const E2E_CLIENT_JS = require('./p2p-e2e-client');
const streamMod = require('./partilha-stream');
const { ProxySocks, cfgProxy } = require('./partilha-proxy');
const { normalizarModoPrivacidade, cadeiaFallback, travessiaNAT } = require('./partilha-nat');
const { ClienteI2P } = require('./partilha-i2p');
const {
  GerenciadorTransportes,
  analisarLink,
  avaliarLink,
  PROTOCOLOS_INFO,
  protocoloExpoeIP,
  validarPrivacidade,
  montarFragmentoChave,
  removerFragmento,
  extrairChaveDeLink,
} = require('./partilha-transportes');

const { empacotarStream, extrairStream, verificarChunkEmDisco, normalizarManifest, decriptarMeta, nomeSeguro, erroAborto, normalizarChunkMB, caminhoChunk } = streamMod;

const PREFERRED_P2P_PORT = 53094;

const esc = (s) => String(s || '').replace(/[<>&'"]/g, (c) => ({ '<': '&lt;', '>': '&gt;', '&': '&amp;', "'": '&#39;', '"': '&quot;' }[c]));
const fmtBytes = (b) => {
  if (!b) return '0 B';
  const u = ['B', 'KB', 'MB', 'GB', 'TB'];
  const i = Math.min(Math.floor(Math.log(b) / Math.log(1024)), u.length - 1);
  return (b / 1024 ** i).toFixed(i ? 1 : 0).replace('.', ',') + ' ' + u[i];
};

const MIME_MAP = {
  '.mp4': 'video/mp4', '.mkv': 'video/x-matroska', '.webm': 'video/webm', '.mov': 'video/quicktime',
  '.mp3': 'audio/mpeg', '.wav': 'audio/wav', '.flac': 'audio/flac', '.ogg': 'audio/ogg', '.m4a': 'audio/mp4',
  '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.png': 'image/png', '.gif': 'image/gif', '.webp': 'image/webp',
  '.pdf': 'application/pdf', '.txt': 'text/plain; charset=utf-8', '.zip': 'application/zip',
};

// Tabela CRC32 rápida para streaming ZIP sem usar disco
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    t[i] = c >>> 0;
  }
  return t;
})();
function crc32Update(crc, buf) {
  let c = (crc ^ 0xffffffff) >>> 0;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function ipLocalLAN() {
  const nets = os.networkInterfaces();
  for (const list of Object.values(nets)) {
    for (const ni of list || []) {
      if (ni.family === 'IPv4' && !ni.internal && /^(192\.168\.|10\.|172\.(1[6-9]|2\d|3[01])\.)/.test(ni.address)) {
        return ni.address;
      }
    }
  }
  return '127.0.0.1';
}

function hashPin(pin, saltHex) {
  const salt = saltHex || crypto.randomBytes(16).toString('hex');
  const h = crypto.scryptSync(String(pin), Buffer.from(salt, 'hex'), 32).toString('hex');
  return { salt, hash: h };
}
function verificarPin(pin, salt, hashEsperado) {
  try {
    const h = crypto.scryptSync(String(pin || ''), Buffer.from(salt, 'hex'), 32);
    const esp = Buffer.from(hashEsperado, 'hex');
    return h.length === esp.length && crypto.timingSafeEqual(h, esp);
  } catch { return false; }
}

class GerenciadorPartilha {
  /**
   * @param {object} o
   * @param {import('./engine').Engine} o.engine
   * @param {string} o.dataDir
   * @param {string} o.cloudflaredPath
   */
  constructor({ engine, dataDir, cloudflaredPath, torPath }) {
    this.e = engine;
    this.dataDir = dataDir;
    this.cloudflaredPath = cloudflaredPath;
    this.torPath = torPath;
    this.arqStore = path.join(dataDir, 'partilhas.json');
    this.arqTrans = path.join(dataDir, 'transferencias.json');
    this.partilhas = new Map(); // id -> share
    this._transferencias = new Map(); // id -> transfer
    this._carregar();
    this._carregarTransferencias();
    this.httpServer = null;
    this.port = 0;
    this.tunnelProc = null;
    this.tunnelClose = null;
    this.tunnelUrl = null;
    this.tunnelProvider = null; // 'cloudflare' | 'cf_http2' | 'cf_token' | 'local' | 'i2p'
    this.tunnelStatus = 'parado'; // parado | iniciando | ativo | local | erro
    this.tunnelErro = '';
    this._secretCookie = crypto.randomBytes(32);
    this._tentativasPin = new Map(); // ip:id -> {n, ate}
    this._sessoesDownload = new Map(); // ip:id -> timestamp (evita contar múltiplos Range requests como vários downloads)
    this._wtClient = null;
    this._torrentsAtivos = new Map(); // id -> WebTorrent.Torrent
    this._torClient = null;
    this._torClientPromise = null;
    this._i2p = null;
    this.proxy = new ProxySocks(() => this.e.config, (...a) => this.log(...a));
    this.transportes = new GerenciadorTransportes({
      configRef: () => this.e.config,
      proxy: this.proxy,
      log: (...a) => this.log(...a),
      onState: () => this.e._emit(),
      dataDir,
    });
    this._tLimpeza = setInterval(() => this._verificarExpiradas().catch(() => {}), 30 * 1000);
  }

  get index() { return this.e.index; }
  get tg() { return this.e.tg; }
  log(...a) { this.e.log(...a); }

  _carregar() {
    try {
      const arr = JSON.parse(fs.readFileSync(this.arqStore, 'utf8'));
      if (Array.isArray(arr)) for (const s of arr) if (s && s.id) this.partilhas.set(s.id, s);
    } catch {}
  }

  _salvar() {
    try {
      const tmp = this.arqStore + '.tmp';
      fs.writeFileSync(tmp, JSON.stringify([...this.partilhas.values()], null, 2), 'utf8');
      fs.renameSync(tmp, this.arqStore);
    } catch {}
  }

  _carregarTransferencias() {
    try {
      const arr = JSON.parse(fs.readFileSync(this.arqTrans, 'utf8'));
      if (Array.isArray(arr)) for (const t of arr) if (t && t.id) this._transferencias.set(t.id, t);
    } catch {}
  }

  _salvarTransferencias() {
    try {
      const tmp = this.arqTrans + '.tmp';
      fs.writeFileSync(tmp, JSON.stringify([...this._transferencias.values()], null, 2), 'utf8');
      fs.renameSync(tmp, this.arqTrans);
    } catch {}
  }

  _listarTransferenciasInfo() {
    return [...this._transferencias.values()]
      .sort((a, b) => (b.criadoEm || 0) - (a.criadoEm || 0))
      .map((t) => ({
        id: t.id,
        tipo: t.tipo, // 'enviar' | 'receber'
        protocolo: t.protocolo,
        nome: t.nome,
        bytes: t.bytes || 0,
        total: t.total || 0,
        estado: t.estado, // 'ativa' | 'pausada' | 'concluida' | 'erro' | 'cancelada'
        etapa: t.etapa || '',
        done: t.done || 0,
        velocidade: t.velocidade || 0,
        criadoEm: t.criadoEm,
        atualizadoEm: t.atualizadoEm,
        destino: t.destino,
        pastaFinal: t.pastaFinal,
        erro: t.erro || null,
        expõeIp: t.expõeIp || false,
        privacidade: t.privacidade || 'estrito',
      }));
  }

  info() {
    const lanIp = ipLocalLAN();
    const lista = [...this.partilhas.values()]
      .sort((a, b) => (b.criadoEm || 0) - (a.criadoEm || 0))
      .map((s) => {
        const expirada = this._estaExpirada(s);
        const frag = s.e2eKey ? `#k=${Buffer.from(s.e2eKey, 'hex').toString('base64url')}` : '';
        const urlLocal = this.port && s.modo === 'web' ? `http://${lanIp}:${this.port}/s/${s.token}${frag}` : null;
        const urlPublica = this.tunnelUrl && s.modo === 'web' ? `${this.tunnelUrl}/s/${s.token}${frag}` : null;
        const wt = s.modo === 'torrent' ? this._torrentsAtivos.get(s.id) : null;
        let link = null, codigoTdShare = null, magnetURI = null, infoHash = null, urlLocal2 = null, urlPublica2 = null, descriptor = null, shareId = null, streamDir = null, tunelModo = null, exposicao = null, privacidade = null, e2e = false;
        if (s.modo === 'web') {
          link = urlPublica || urlLocal;
          e2e = !!s.e2eKey;
          tunelModo = this.e.config.tunnelModo || 'auto';
          const ctx = { config: this.e.config, privacidade: normalizarModoPrivacidade(this.e.config.privacidadePadrao), tunnelModo: tunelModo };
          exposicao = protocoloExpoeIP('web', ctx) ? 'Expõe IP' : 'Oculta IP';
          privacidade = normalizarModoPrivacidade(this.e.config.privacidadePadrao);
        } else if (s.modo === 'tdshare') {
          codigoTdShare = s.codigoTdShare;
          e2e = true;
          exposicao = 'Oculta IP';
          privacidade = 'estrito';
        } else if (s.modo === 'torrent') {
          magnetURI = s.magnetURI;
          infoHash = s.infoHash;
          e2e = !!s.e2eKey;
          exposicao = 'Expõe IP';
          privacidade = 'direto';
        } else if (['libp2p', 'ipfs', 'dht', 'zeronet'].includes(s.modo)) {
          link = s.link || null;
          descriptor = s.descriptor || null;
          shareId = s.shareId || s.id;
          streamDir = s.streamDir || null;
          e2e = true;
          const ctx = { config: this.e.config, privacidade: s.privacidade || 'estrito', tunnelModo: null };
          exposicao = protocoloExpoeIP(s.modo, ctx) ? 'Expõe IP' : 'Oculta IP';
          privacidade = s.privacidade || 'estrito';
          tunelModo = s.tunelModo || null;
        }
        return {
          id: s.id,
          modo: s.modo,
          protocolo: s.modo,
          origem: s.origem || 'td',
          e2e,
          path: s.path,
          nome: s.nome,
          isDir: !!s.isDir,
          bytes: s.bytes || 0,
          totalItens: s.totalItens || 1,
          criadoEm: s.criadoEm,
          expiresAt: s.expiresAt || null,
          maxDownloads: s.maxDownloads || 0,
          downloads: s.downloads || 0,
          temPin: !!s.pinHash,
          expirada,
          link,
          codigoTdShare,
          magnetURI,
          infoHash,
          urlPublica: urlPublica2,
          urlLocal: urlLocal2,
          descriptor,
          shareId,
          streamDir,
          tunelModo,
          exposicao,
          privacidade,
          temTorrentFile: !!s.torrentFileB64,
          torrentPeers: wt ? wt.numPeers : 0,
          torrentUploaded: wt ? wt.uploaded : 0,
        };
      });
    return {
      privacidadePadrao: normalizarModoPrivacidade(this.e.config.privacidadePadrao),
      proxy: this.proxy.info(),
      nat: this.transportes.natInfo(),
      protocolos: PROTOCOLOS_INFO,
      transferencias: this._listarTransferenciasInfo(),
      chunksMB: normalizarChunkMB(this.e.config.chunksMB),
      retomadaAuto: this.e.config.retomadaAuto !== false,
      tunnelModo: this.e.config.tunnelModo || 'auto',
      i2p: this._i2p ? { ativo: true, endereco: this._i2p.endereco } : { ativo: false },
      socksAtivo: !!this.e.config.socksAtivo,
      socksHost: this.e.config.socksHost || '127.0.0.1',
      socksPort: this.e.config.socksPort || 40000,
      socksForcarTcp: this.e.config.socksForcarTcp !== false,
      killSwitch: this.e.config.killSwitch !== false,
      libp2pRelay: this.e.config.libp2pRelay || '',
      libp2pRelayOnly: !!this.e.config.libp2pRelayOnly,
      libp2pBootstrap: this.e.config.libp2pBootstrap || '',
      ipfsApi: this.e.config.ipfsApi || 'http://127.0.0.1:5001',
      ipfsAtravesProxy: !!this.e.config.ipfsAtravesProxy,
      zeronetUrl: this.e.config.zeronetUrl || 'http://127.0.0.1:43110',
      zeronetSite: this.e.config.zeronetSite || '',
      zeronetWrapperKey: this.e.config.zeronetWrapperKey || '',
      tunnelStatus: this.tunnelStatus,
      tunnelUrl: this.tunnelUrl,
      tunnelProvider: this.tunnelProvider,
      cfPublicUrl: this.e.config.cfPublicUrl || '',
      temCfToken: !!this.e.config.cfToken,
      tunnelErro: this.tunnelErro,
      port: this.port,
      ativas: lista,
      progresso: this._prog || null,
    };
  }

  _estaExpirada(s) {
    if (!s || s.revogada) return true;
    if (s.expiresAt && Date.now() >= s.expiresAt) return true;
    if (s.maxDownloads > 0 && (s.downloads || 0) >= s.maxDownloads) return true;
    return false;
  }

  async iniciarSeNecessario() {
    await this._verificarExpiradas();
    await this.proxy.verificar();
    const temWebAtiva = [...this.partilhas.values()].some((s) => s.modo === 'web' && !this._estaExpirada(s));
    if (temWebAtiva) this.garantirTunel().catch(() => {});
    for (const s of this.partilhas.values()) {
      if (!this._estaExpirada(s)) {
        if (s.modo === 'torrent') {
          const alvo = s.stageTarget || s.path;
          if (alvo && fs.existsSync(alvo)) {
            this._iniciarSeedTorrent(s.id, alvo, s.nome).catch(() => {});
          }
        } else if (['libp2p', 'ipfs', 'dht', 'zeronet'].includes(s.modo) && s.streamDir && fs.existsSync(path.join(s.streamDir, 'manifest.json'))) {
          const manPath = path.join(s.streamDir, 'manifest.json');
          let manifest;
          try { manifest = JSON.parse(await fs.promises.readFile(manPath, 'utf8')); } catch { continue; }
          const ok = await this.transportes.republicarStream({ protocolo: s.modo, shareId: s.id, streamDir: s.streamDir, manifest, privacidade: s.privacidade || 'estrito' });
          if (!ok) this.log(`Falha ao reativar partilha ${s.modo}: ${s.nome}`);
        }
      }
    }
    // Retomar transferências pendentes se habilitado
    if (this.e.config.retomadaAuto !== false) {
      for (const t of this._transferencias.values()) {
        if (t.estado === 'pausada' || (t.estado === 'ativa' && t.protocolo && ['libp2p', 'ipfs', 'dht', 'torrent', 'zeronet'].includes(t.protocolo))) {
          this._retomarTransferencia(t.id).catch(() => {});
        }
      }
    }
  }

  _pararTorrentShare(s) {
    if (!s) return;
    const wt = this._torrentsAtivos.get(s.id);
    if (wt) {
      this._torrentsAtivos.delete(s.id);
      try { wt.destroy(); } catch {}
    }
    if (s.stageDir) {
      try { fs.rmSync(s.stageDir, { recursive: true, force: true }); } catch {}
    }
  }

  async _verificarExpiradas() {
    let mudou = false;
    for (const [id, s] of [...this.partilhas.entries()]) {
      if (!this._estaExpirada(s)) continue;
      if (s.modo === 'tdshare' && s.channelRef && !s.canalApagado && this.tg && this.tg.peer) {
        await this.tg.apagarCanalPartilha(s.channelRef).catch(() => {});
        s.canalApagado = true;
      }
      if (s.modo === 'torrent') this._pararTorrentShare(s);
      if (['libp2p', 'ipfs', 'dht', 'zeronet'].includes(s.modo)) {
        try { await this.transportes.pararPublicacao(s.modo, s.id); } catch {}
        if (s.streamDir && fs.existsSync(s.streamDir)) {
          try { await fs.promises.rm(s.streamDir, { recursive: true, force: true }); } catch {}
        }
      }
      this.partilhas.delete(id);
      mudou = true;
      this.log(`Partilha expirada e encerrada: ${s.nome}`);
    }
    if (mudou) {
      this._salvar();
      this._pararTunelSeOcioso();
      this.e._emit();
    }
  }

  _pararTunelAtual() {
    if (this.tunnelProc) {
      try { this.tunnelProc.kill(); } catch {}
      this.tunnelProc = null;
    }
    if (this.tunnelClose) {
      try { this.tunnelClose(); } catch {}
      this.tunnelClose = null;
    }
    this.tunnelUrl = null;
    this.tunnelProvider = null;
  }

  _pararTunelSeOcioso() {
    const temWebAtiva = [...this.partilhas.values()].some((s) => s.modo === 'web' && !this._estaExpirada(s));
    if (!temWebAtiva && (this.tunnelProc || this.tunnelClose || this.tunnelUrl)) {
      this._pararTunelAtual();
      this.tunnelStatus = 'parado';
      this.e._emit();
    }
  }

  async _garantirServidorHttp() {
    if (this.httpServer) return this.port;
    return new Promise((resolve, reject) => {
      const srv = http.createServer((req, res) => {
        req.on('error', () => {});
        res.on('error', () => {});
        this._tratarHttp(req, res).catch((e) => {
          const msg = (e && e.message) ? e.message : String(e || 'erro desconhecido');
          if (!/ECONNRESET|EPIPE|ERR_STREAM|ABORT/i.test(msg)) {
            this.log('Erro HTTP P2P:', msg);
          }
          if (res.destroyed || res.writableEnded) return;
          try {
            if (!res.headersSent) res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
            res.end('Erro interno: ' + msg);
          } catch {}
        });
      });
      srv.requestTimeout = 0;
      srv.headersTimeout = 60000;
      srv.keepAliveTimeout = 30000;
      srv.on('clientError', (_err, socket) => {
        try { if (socket && socket.writable && !socket.destroyed) socket.end('HTTP/1.1 400 Bad Request\r\n\r\n'); } catch {}
      });
      const tentarOuvir = (porta, permitirFallback) => {
        const onListenErr = (err) => {
          if (permitirFallback && err && err.code === 'EADDRINUSE') {
            return tentarOuvir(0, false);
          }
          reject(err);
        };
        const iniciarListen = () => {
          srv.once('error', onListenErr);
          srv.listen({ port: porta, host: '::', ipv6Only: false }, () => {
            srv.removeListener('error', onListenErr);
            srv.on('error', (err) => this.log('Erro no servidor HTTP P2P:', err.message));
            this.httpServer = srv;
            this.port = srv.address().port;
            resolve(this.port);
          });
        };
        if (porta > 0 && permitirFallback) {
          const probe = net.createServer();
          probe.once('error', () => tentarOuvir(0, false));
          probe.listen(porta, '0.0.0.0', () => probe.close(() => iniciarListen()));
        } else {
          iniciarListen();
        }
      };
      tentarOuvir(PREFERRED_P2P_PORT, true);
    });
  }

  setTunnelConfig({ modo, cfToken, cfPublicUrl }) {
    const modos = ['auto', 'cf_quic', 'cf_http2', 'cf_token', 'tor', 'ipv6', 'localtunnel', 'local'];
    this.e.config.tunnelModo = modos.includes(modo) ? modo : 'auto';
    if (cfToken !== undefined) this.e.config.cfToken = String(cfToken || '').trim();
    if (cfPublicUrl !== undefined) {
      const u = String(cfPublicUrl || '').trim().replace(/\/+$/, '');
      this.e.config.cfPublicUrl = u && /^https:\/\//i.test(u) ? u : '';
    }
    this.e.saveConfig(this.e.config);
    this._pararTunelAtual();
    this.tunnelStatus = this.e.config.tunnelModo === 'local' ? 'local' : 'parado';
    this.tunnelErro = '';
    this.e._emit();
    const temWebAtiva = [...this.partilhas.values()].some((s) => s.modo === 'web' && !this._estaExpirada(s));
    if (temWebAtiva && this.e.config.tunnelModo !== 'local') {
      this.garantirTunel(true).catch(() => {});
    }
    return this.info();
  }

  async _verificarUrlPublica(url, extraHeaders = {}) {
    try {
      const host = new URL(url).hostname;
      // Verifica DNS primeiro sem poluir cache se ainda não propagou
      const dnsOk = await new Promise((resolve) => {
        const r = new dns.Resolver();
        r.setServers(['1.1.1.1', '8.8.8.8']);
        r.resolve4(host, (e4, a4) => {
          if (!e4 && a4 && a4.length) return resolve(true);
          r.resolve6(host, (e6, a6) => resolve(!e6 && a6 && a6.length));
        });
      });
      if (!dnsOk) return false;
    } catch {
      return false;
    }
    return new Promise((resolve) => {
      const req = https.get(`${url}/__ping`, { agent: false, timeout: 5000, headers: extraHeaders }, (res) => {
        let b = '';
        res.on('data', (c) => { b += c; });
        res.on('end', () => resolve(res.statusCode === 200 && b.includes('TELE_P2P_OK')));
      });
      req.on('error', () => resolve(false));
      req.on('timeout', () => { try { req.destroy(); } catch {} resolve(false); });
    });
  }

  async _tentarCloudflare(extraArgs = []) {
    if (!this.cloudflaredPath || !fs.existsSync(this.cloudflaredPath)) return null;
    return new Promise((resolve) => {
      let proc;
      try {
        proc = spawn(this.cloudflaredPath, ['tunnel', '--url', `http://127.0.0.1:${this.port}`, '--no-autoupdate', ...extraArgs], {
          windowsHide: true,
          stdio: ['ignore', 'pipe', 'pipe'],
        });
      } catch (e) {
        this.log('Erro ao iniciar cloudflared:', e.message);
        return resolve(null);
      }

      let terminado = false;
      let candidatoUrl = null;
      let lastLogs = '';
      const concluir = (res) => {
        if (terminado) return;
        terminado = true;
        clearTimeout(timer);
        if (!res) {
          try { proc.kill(); } catch {}
        }
        resolve(res);
      };

      const timer = setTimeout(() => {
        this.log('Cloudflare Quick Tunnel não ficou acessível a tempo.' + (lastLogs ? ' ' + lastLogs.slice(-220) : ''));
        concluir(null);
      }, 22000);

      const verificarEmLoop = async (url) => {
        for (let i = 0; i < 6 && !terminado; i++) {
          await new Promise((r) => setTimeout(r, 2000));
          if (terminado) return;
          const ok = await this._verificarUrlPublica(url);
          if (ok) {
            return concluir({ url, provider: 'cloudflare', proc, close: () => { try { proc.kill(); } catch {} } });
          }
        }
        if (!terminado) {
          this.log(`Cloudflare gerou ${url}, mas o DNS/túnel não respondeu (trocando para provedor alternativo).`);
          concluir(null);
        }
      };

      const onOut = (chunk) => {
        const txt = chunk.toString('utf8');
        lastLogs = (lastLogs + txt).slice(-1200);
        const m = txt.match(/https:\/\/[a-z0-9-]+\.trycloudflare\.com/i);
        if (m && !candidatoUrl) {
          candidatoUrl = m[0];
          verificarEmLoop(candidatoUrl).catch(() => concluir(null));
        }
      };
      if (proc.stdout) { proc.stdout.on('data', onOut); proc.stdout.on('error', () => {}); }
      if (proc.stderr) { proc.stderr.on('data', onOut); proc.stderr.on('error', () => {}); }
      proc.on('error', (err) => {
        this.log('Erro no processo cloudflared:', err.message);
        concluir(null);
      });
      proc.on('exit', (code) => {
        if (!terminado) {
          this.log(`cloudflared encerrou antes de ficar ativo (código ${code}).`);
          concluir(null);
        } else if (this.tunnelProc === proc) {
          this.tunnelProc = null;
          this.tunnelUrl = null;
          this.tunnelProvider = null;
          this.tunnelStatus = 'parado';
          this.e._emit();
          const temWebAtiva = [...this.partilhas.values()].some((s) => s.modo === 'web' && !this._estaExpirada(s));
          if (temWebAtiva) setTimeout(() => this.garantirTunel().catch(() => {}), 2000);
        }
      });
    });
  }

  async _tentarCloudflareToken(token, publicUrl) {
    if (!this.cloudflaredPath || !fs.existsSync(this.cloudflaredPath)) return null;
    if (!token) return null;
    return new Promise((resolve) => {
      let proc;
      try {
        proc = spawn(this.cloudflaredPath, ['tunnel', '--no-autoupdate', 'run', '--token', token], {
          windowsHide: true,
          stdio: ['ignore', 'pipe', 'pipe'],
        });
      } catch (e) {
        this.log('Erro ao iniciar cloudflared (token):', e.message);
        return resolve(null);
      }
      let terminado = false;
      const concluir = (res) => {
        if (terminado) return;
        terminado = true;
        clearTimeout(timer);
        if (!res) { try { proc.kill(); } catch {} }
        resolve(res);
      };
      const timer = setTimeout(() => {
        this.log('Túnel Cloudflare (Token) não conectou a tempo.');
        concluir(null);
      }, 22000);
      const onOut = async (chunk) => {
        const txt = chunk.toString('utf8');
        if (/Registered tunnel connection/i.test(txt) && !terminado) {
          if (publicUrl) {
            const ok = await this._verificarUrlPublica(publicUrl);
            if (!ok) {
              this.log(`Túnel Cloudflare (Token) conectou, mas ${publicUrl} não respondeu ao /__ping.`);
              return concluir(null);
            }
          }
          concluir({ url: publicUrl || '', provider: 'cf_token', proc, close: () => { try { proc.kill(); } catch {} } });
        }
      };
      if (proc.stdout) { proc.stdout.on('data', (d) => onOut(d).catch(() => {})); proc.stdout.on('error', () => {}); }
      if (proc.stderr) { proc.stderr.on('data', (d) => onOut(d).catch(() => {})); proc.stderr.on('error', () => {}); }
      proc.on('error', (err) => { this.log('Erro no cloudflared (token):', err.message); concluir(null); });
      proc.on('exit', (code) => {
        if (!terminado) {
          this.log(`cloudflared (token) saiu antes de conectar (código ${code}).`);
          concluir(null);
        } else if (this.tunnelProc === proc) {
          this.tunnelProc = null;
          this.tunnelUrl = null;
          this.tunnelProvider = null;
          this.tunnelStatus = 'parado';
          this.e._emit();
        }
      });
    });
  }

  async _tentarTorOnion() {
    const torExe = this.torPath && fs.existsSync(this.torPath) ? this.torPath : null;
    if (!torExe) {
      this.log('Tor (tor.exe) não encontrado em vendor/tor.');
      return null;
    }
    const torBase = path.join(this.dataDir, 'tor-onion');
    const torData = path.join(torBase, 'data');
    const hsDir = path.join(torBase, 'hidden_service');
    fs.mkdirSync(torBase, { recursive: true });
    const torrc = path.join(torBase, 'torrc');
    const q = (p) => `"${String(p).replace(/\\/g, '\\\\')}"`;
    fs.writeFileSync(torrc, [
      `DataDirectory ${q(torData)}`,
      'SocksPort 0',
      `HiddenServiceDir ${q(hsDir)}`,
      'HiddenServiceVersion 3',
      `HiddenServicePort 80 127.0.0.1:${this.port}`,
    ].join('\r\n'), 'utf8');

    return new Promise((resolve) => {
      let proc;
      try {
        proc = spawn(torExe, ['-f', torrc], { windowsHide: true, stdio: ['ignore', 'pipe', 'pipe'] });
      } catch (e) {
        this.log('Erro ao iniciar Tor:', e.message);
        return resolve(null);
      }

      let terminado = false;
      let lastLogs = '';
      const concluir = (res) => {
        if (terminado) return;
        terminado = true;
        clearTimeout(timer);
        if (!res) { try { proc.kill(); } catch {} }
        resolve(res);
      };

      const timer = setTimeout(() => {
        this.log('Tor demorou demais para conectar (Bootstrapped).' + (lastLogs ? ' ' + lastLogs.slice(-220) : ''));
        concluir(null);
      }, 45000);

      const onOut = (chunk) => {
        const txt = chunk.toString('utf8');
        lastLogs = (lastLogs + txt).slice(-1200);
        if (/Bootstrapped 100%/i.test(txt) && !terminado) {
          const hostFile = path.join(hsDir, 'hostname');
          let onion = '';
          try { onion = fs.readFileSync(hostFile, 'utf8').trim(); } catch {}
          if (onion && onion.endsWith('.onion')) {
            concluir({
              url: `http://${onion}`,
              provider: 'tor',
              proc,
              close: () => { try { proc.kill(); } catch {} },
            });
          } else {
            this.log('Tor conectou, mas não gerou endereço .onion.');
            concluir(null);
          }
        }
      };

      if (proc.stdout) { proc.stdout.on('data', onOut); proc.stdout.on('error', () => {}); }
      if (proc.stderr) { proc.stderr.on('data', onOut); proc.stderr.on('error', () => {}); }
      proc.on('error', (err) => { this.log('Erro no processo Tor:', err.message); concluir(null); });
      proc.on('exit', (code) => {
        if (!terminado) {
          this.log(`Tor encerrou antes de conectar (código ${code}): ${lastLogs.slice(-300)}`);
          concluir(null);
        } else if (this.tunnelProc === proc) {
          this.tunnelProc = null;
          this.tunnelUrl = null;
          this.tunnelProvider = null;
          this.tunnelStatus = 'parado';
          this.e._emit();
        }
      });
    });
  }

  _obterIpv6PublicoLocal() {
    const ifs = os.networkInterfaces();
    const candidatos = [];
    for (const lista of Object.values(ifs)) {
      for (const info of (lista || [])) {
        if (info.internal || info.family !== 'IPv6') continue;
        const addr = String(info.address || '').split('%')[0];
        if (!addr || addr === '::1') continue;
        const low = addr.toLowerCase();
        if (low.startsWith('fe80:') || low.startsWith('fc') || low.startsWith('fd')) continue;
        candidatos.push(addr);
      }
    }
    return candidatos[0] || null;
  }

  async _tentarIpv6Direto() {
    const ipv6 = this._obterIpv6PublicoLocal();
    if (!ipv6) return null;
    const baseUrl = `http://[${ipv6}]:${this.port}`;
    const ok = await new Promise((resolve) => {
      const req = http.get(`${baseUrl}/__ping`, { timeout: 4000 }, (res) => {
        const c = [];
        res.on('data', (d) => c.push(d));
        res.on('end', () => resolve(res.statusCode === 200 && Buffer.concat(c).toString('utf8').includes('TELE_P2P_OK')));
      });
      req.on('error', () => resolve(false));
      req.on('timeout', () => { req.destroy(); resolve(false); });
    });
    if (!ok) return null;
    return {
      url: baseUrl,
      provider: 'ipv6',
      proc: null,
      close: () => {},
    };
  }

  async _tentarLocalTunnel() {
    let localtunnel;
    try { localtunnel = require('localtunnel'); } catch { return null; }
    try {
      const tunnel = await localtunnel({ port: this.port });
      if (!tunnel || !tunnel.url) {
        try { tunnel?.close?.(); } catch {}
        return null;
      }
      tunnel.on('error', (err) => {
        this.log('Erro no LocalTunnel:', err?.message || err);
      });
      tunnel.on('close', () => {
        if (this.tunnelUrl === tunnel.url) {
          this.tunnelUrl = null;
          this.tunnelProvider = null;
          this.tunnelStatus = 'parado';
          this.e._emit();
        }
      });
      return {
        url: tunnel.url,
        provider: 'localtunnel',
        proc: null,
        close: () => { try { tunnel.close(); } catch {} },
      };
    } catch (e) {
      this.log('Falha ao iniciar LocalTunnel:', e?.message || e);
      return null;
    }
  }

  async garantirTunel(forcar = false) {
    await this._garantirServidorHttp();
    const modo = this.e.config.tunnelModo || 'auto';
    if (modo === 'local') {
      this._pararTunelAtual();
      this.tunnelProvider = 'local';
      this.tunnelStatus = 'local';
      this.tunnelErro = '';
      this.e._emit();
      return null;
    }

    if (!forcar && this.tunnelUrl && (this.tunnelProc || this.tunnelClose)) return this.tunnelUrl;
    if (this._tunnelPromise) return this._tunnelPromise;

    if (forcar) this._pararTunelAtual();

    this._tunnelPromise = (async () => {
      this.tunnelStatus = 'iniciando';
      this.tunnelErro = '';
      this.e._emit();

      let res = null;
      if (modo === 'tor') {
        res = await this._tentarTorOnion();
      } else if (modo === 'ipv6') {
        res = await this._tentarIpv6Direto();
      } else if (modo === 'localtunnel') {
        res = await this._tentarLocalTunnel();
      } else if (modo === 'cf_token') {
        const tok = this.e.config.cfToken || '';
        const pub = this.e.config.cfPublicUrl || '';
        if (!tok || !pub) {
          this.tunnelStatus = 'erro';
          this.tunnelErro = 'Configure o Token e a URL pública HTTPS do seu túnel Cloudflare nas opções acima.';
          this.e._emit();
          return null;
        }
        res = await this._tentarCloudflareToken(tok, pub);
      } else if (modo === 'cf_quic') {
        res = await this._tentarCloudflare();
      } else if (modo === 'cf_http2') {
        res = await this._tentarCloudflare(['--protocol', 'http2', '--edge-ip-version', '4']);
        if (res) res.provider = 'cf_http2';
      } else {
        // 'auto': Cloudflare QUIC -> Cloudflare HTTP/2 (100% sem expor IP público)
        res = await this._tentarCloudflare();
        if (!res) {
          res = await this._tentarCloudflare(['--protocol', 'http2', '--edge-ip-version', '4']);
          if (res) res.provider = 'cf_http2';
        }
      }

      if (res && res.url) {
        this.tunnelUrl = res.url;
        this.tunnelProvider = res.provider;
        this.tunnelProc = res.proc || null;
        this.tunnelClose = res.close || null;
        this.tunnelStatus = 'ativo';
        this.tunnelErro = '';
        this.log(`Túnel P2P público ativo (${res.provider}): ${res.url}`);
        this.e._emit();
        return this.tunnelUrl;
      }

      this.tunnelStatus = 'erro';
      this.tunnelErro = modo === 'cf_token'
        ? 'Não foi possível ligar o túnel Cloudflare com esse Token/URL.'
        : modo === 'tor'
          ? 'Não foi possível ligar o Modo Cebola (Tor). Verifique se a sua rede não bloqueia a rede Tor.'
          : modo === 'ipv6'
            ? 'Nenhum endereço IPv6 público acessível foi encontrado neste computador/rede.'
            : modo === 'localtunnel'
              ? 'Não foi possível ligar ao LocalTunnel neste momento.'
              : 'A Cloudflare (trycloudflare.com) não respondeu no DNS neste momento. Use o Modo Cebola (Tor), IPv6 Direto, LocalTunnel, Passe TeleDisco ou Rede Local.';
      this.log('Túnel público indisponível; mantendo apenas link local (sem expor IP público).');
      this.e._emit();
      return null;
    })().finally(() => { this._tunnelPromise = null; });

    return this._tunnelPromise;
  }

  _coletarArquivos(alvoPath, origem = 'td') {
    if (origem === 'pc') {
      if (!alvoPath || !fs.existsSync(alvoPath)) throw new Error('Arquivo ou pasta do PC não encontrado (foi movido ou apagado?).');
      const st = fs.statSync(alvoPath);
      const nomePc = path.basename(alvoPath) || alvoPath;
      if (!st.isDirectory()) {
        return { node: { path: alvoPath }, nome: nomePc, isDir: false, arquivos: [{ rel: nomePc, node: { size: st.size, local: alvoPath, path: alvoPath } }], bytes: st.size };
      }
      const arquivos = [];
      let bytes = 0;
      const walk = (d, relBase) => {
        let itens = [];
        try { itens = fs.readdirSync(d, { withFileTypes: true }); } catch { return; }
        for (const it of itens) {
          const full = path.join(d, it.name);
          const rel = relBase ? `${relBase}/${it.name}` : it.name;
          if (it.isDirectory()) walk(full, rel);
          else if (it.isFile()) {
            let sz = 0;
            try { sz = fs.statSync(full).size; } catch { continue; }
            arquivos.push({ rel, node: { size: sz, local: full, path: full } });
            bytes += sz;
            if (arquivos.length > 20000) throw new Error('Pasta grande demais para partilhar (mais de 20.000 arquivos).');
          }
        }
      };
      walk(alvoPath, '');
      if (!arquivos.length) throw new Error('Esta pasta do PC está vazia.');
      arquivos.sort((a, b) => a.rel.localeCompare(b.rel, 'pt-BR'));
      return { node: { path: alvoPath }, nome: nomePc, isDir: true, arquivos, bytes };
    }
    const node = this.index.get(alvoPath);
    if (!node) throw new Error('Arquivo ou pasta não encontrado na unidade.');
    if (node.type === 'file') {
      return { node, isDir: false, arquivos: [{ rel: baseOf(node.path), node }], bytes: node.size || 0 };
    }
    const baseLen = node.path === '/' ? 1 : node.path.length + 1;
    const arquivos = [];
    let bytes = 0;
    const walk = (k) => {
      for (const ck of this.index.children.get(k) || []) {
        const nd = this.index.nodes.get(ck);
        if (!nd) continue;
        if (nd.type === 'dir') walk(ck);
        else {
          arquivos.push({ rel: nd.path.slice(baseLen), node: nd });
          bytes += nd.size || 0;
        }
      }
    };
    walk(keyOf(node.path));
    if (!arquivos.length) throw new Error('Esta pasta está vazia.');
    arquivos.sort((a, b) => a.rel.localeCompare(b.rel, 'pt-BR'));
    return { node, isDir: true, arquivos, bytes };
  }

  /** Cria uma nova partilha (modo 'web' = Link Direto P2P no navegador | modo 'tdshare' = Passe TeleDisco). */
  /** Lê bytes [start,end] de um item (arquivo local do PC ou arquivo da unidade no Telegram, já descriptografado). */
  async *_lerItem(node, start, end) {
    if (end < start) return;
    if (node.local) {
      const rs = fs.createReadStream(node.local, { start, end, highWaterMark: 1024 * 1024 });
      try {
        for await (const c of rs) yield c;
      } finally {
        rs.on('error', () => {});
        try { rs.destroy(); } catch {}
      }
      return;
    }
    let decipher = null;
    if (node.enc) {
      const k = validarChave(this.e.config.cryptoSenha || '', node.enc);
      decipher = criarTransformCripto(k, node.enc, start);
    }
    let partStart = 0;
    for (const part of node.parts || []) {
      const partEnd = partStart + part.size - 1;
      if (partEnd >= start && partStart <= end) {
        const ps = Math.max(start, partStart) - partStart;
        const pe = Math.min(end, partEnd) - partStart;
        for await (const raw of this.tg.readRange(part, ps, pe)) yield decipher ? decipher.update(raw) : raw;
      }
      partStart += part.size;
    }
  }

  async criarPartilha({ path: alvoPath, origem = 'td', modo = 'web', expiraHoras = 24, maxDownloads = 0, pin = '', privacidade = null, tunel = null }) {
    origem = origem === 'pc' ? 'pc' : 'td';
    if (!this.tg || !this.tg.peer) throw new Error('Conecte ao Telegram primeiro.');
    const col = this._coletarArquivos(alvoPath, origem);
    const { node, isDir, arquivos, bytes } = col;
    if (arquivos.some((x) => x.node.enc)) {
      const sLocal = this.e.config.cryptoSenha || '';
      if (!sLocal) throw new Error('Esta seleção contém arquivos criptografados: configure sua senha em Configurações primeiro.');
      validarChave(sLocal, arquivos.find((x) => x.node.enc).node.enc);
    }

    const hrs = Number(expiraHoras) || 0;
    const expiresAt = hrs > 0 ? Date.now() + Math.round(hrs * 3600 * 1000) : null;
    const maxDl = Math.max(0, parseInt(maxDownloads, 10) || 0);
    const pinClean = String(pin || '').trim();
    const pinData = pinClean ? hashPin(pinClean) : null;
    const nome = col.nome || (node.path === '/' ? 'Disco Completo' : baseOf(node.path));
    const id = crypto.randomBytes(6).toString('hex');
    const priv = normalizarModoPrivacidade(privacidade || this.e.config.privacidadePadrao);
    const tunnelModo = tunel || this.e.config.tunnelModo || 'auto';

    // Modos existentes preservados
    if (modo === 'web' || modo === 'tor') {
      const tunelEfetivo = modo === 'tor' ? 'tor' : tunnelModo;
      if (modo === 'tor' && this.e.config.tunnelModo !== 'tor') {
        this.e.config.tunnelModo = 'tor';
        this.e.saveConfig(this.e.config);
        this._pararTunelAtual();
      }
      validarPrivacidade({ protocolo: modo === 'tor' ? 'tor' : 'web', privacidade: priv, config: this.e.config, tunnelModo: tunelEfetivo });
      const token = crypto.randomBytes(18).toString('base64url');
      const registro = {
        id,
        modo: 'web',
        subModo: modo,
        origem,
        e2eKey: crypto.randomBytes(32).toString('hex'),
        token,
        path: node.path,
        nome,
        isDir,
        bytes,
        totalItens: arquivos.length,
        criadoEm: Date.now(),
        expiresAt,
        maxDownloads: maxDl,
        downloads: 0,
        pinSalt: pinData ? pinData.salt : null,
        pinHash: pinData ? pinData.hash : null,
      };
      this.partilhas.set(id, registro);
      this._salvar();
      await this.garantirTunel();
      this.log(`Partilha P2P ${modo === 'tor' ? 'Tor (.onion)' : 'Web'} criada para "${nome}" (${hrs > 0 ? hrs + 'h' : 'sem expiração'}).`);
      this.e._emit();
      return this.info().ativas.find((x) => x.id === id);
    }

    if (modo === 'torrent') {
      if (priv === 'estrito') throw new Error('Modo Estrito (Ocultar IP) não permite Torrent direto. Use o modo Direto ou outro protocolo.');
      let seedTarget = node.path;
      let stageDir = null;
      let stageTarget = null;
      if (origem === 'td') {
        stageDir = path.join(this.dataDir, 'torrent-stage', id);
        fs.mkdirSync(stageDir, { recursive: true });
        stageTarget = isDir ? path.join(stageDir, nome) : path.join(stageDir, nome);
        if (isDir) fs.mkdirSync(stageTarget, { recursive: true });
        this._prog = { etapa: `Preparando "${nome}" para Torrent...`, done: 0, total: bytes };
        this.e._emit();
        let done = 0;
        try {
          for (const it of arquivos) {
            const dest = isDir ? path.join(stageTarget, it.rel.split('/').join(path.sep)) : stageTarget;
            fs.mkdirSync(path.dirname(dest), { recursive: true });
            const ws = fs.createWriteStream(dest);
            try {
              if ((it.node.size || 0) > 0) {
                for await (const b of this._lerItem(it.node, 0, it.node.size - 1)) {
                  ws.write(b);
                  done += b.length;
                  this._prog = { etapa: `Preparando Torrent: ${path.basename(dest)}`, done, total: bytes };
                  this.e._emit();
                }
              }
              await new Promise((r, rej) => { ws.on('error', rej); ws.end(r); });
            } catch (err) {
              try { ws.destroy(); } catch {}
              throw err;
            }
          }
          seedTarget = stageTarget;
        } catch (err) {
          try { fs.rmSync(stageDir, { recursive: true, force: true }); } catch {}
          this._prog = null;
          this.e._emit();
          throw err;
        } finally {
          this._prog = null;
          this.e._emit();
        }
      }
      const tInfo = await this._iniciarSeedTorrent(id, seedTarget, nome);
      const registro = {
        id,
        modo: 'torrent',
        origem,
        path: node.path,
        nome,
        isDir,
        bytes,
        totalItens: arquivos.length,
        criadoEm: Date.now(),
        expiresAt,
        maxDownloads: maxDl,
        downloads: 0,
        magnetURI: tInfo.magnetURI,
        infoHash: tInfo.infoHash,
        torrentFileB64: tInfo.torrentFileB64,
        stageDir,
        stageTarget,
        privacidade: 'direto',
        exposicao: 'Expõe IP',
      };
      this.partilhas.set(id, registro);
      this._salvar();
      this.log(`Partilha Torrent criada para "${nome}" (${tInfo.infoHash}).`);
      this.e._emit();
      return this.info().ativas.find((x) => x.id === id);
    }

    if (modo === 'tdshare') {
      if (this._criandoPasse) throw new Error('Já existe um Passe TeleDisco sendo preparado. Aguarde concluir.');
      this._criandoPasse = true;
      this._prog = { etapa: `Criando canal temporário para "${nome}"...`, done: 0, total: bytes };
      this.e._emit();

      let channelRef = null;
      try {
        const ch = await this.tg.criarCanalPartilha({
          titulo: nome,
          expireDate: expiresAt,
          usageLimit: maxDl > 0 ? maxDl : undefined,
        });
        channelRef = ch.ref;
        const shareKey = crypto.randomBytes(32);
        const ramKB = Math.max(512, Math.min(2097152, Number(this.e.config.ramUploadKB) || 131072));
        const senhaLocal = this.e.config.cryptoSenha || '';
        const itensPasse = [];
        let globalDone = 0;

        for (let idxArq = 0; idxArq < arquivos.length; idxArq++) {
          const { rel, node: arqNode } = arquivos[idxArq];
          const fSize = arqNode.size || 0;
          const fIv = crypto.randomBytes(16);
          if (fSize === 0 || (!arqNode.local && (!arqNode.parts || !arqNode.parts.length))) {
            itensPasse.push({ rel, size: 0, iv: fIv.toString('hex'), parts: [] });
            continue;
          }

          let decipherLocal = null;
          if (arqNode.enc) {
            const kLocal = validarChave(senhaLocal, arqNode.enc);
            decipherLocal = criarTransformCripto(kLocal, arqNode.enc, 0);
          }
          const cipherShare = criarTransformCripto(shareKey, { alg: 'aes-256-ctr', iv: fIv.toString('hex') }, 0);
          const self = this;
          async function* lerClaro() {
            yield* self._lerItem(arqNode, 0, fSize - 1);
          }
          const it = lerClaro()[Symbol.asyncIterator]();
          let pending = Buffer.alloc(0);
          const readExact = async (n) => {
            const chunks = [];
            let got = 0;
            if (pending.length) {
              if (pending.length >= n) {
                const out = pending.subarray(0, n);
                pending = pending.subarray(n);
                return cipherShare.update(out);
              }
              chunks.push(pending);
              got += pending.length;
              pending = Buffer.alloc(0);
            }
            while (got < n) {
              const { value, done } = await it.next();
              if (done) throw new Error('Leitura interrompida ao preparar partilha.');
              const b = Buffer.isBuffer(value) ? value : Buffer.from(value);
              const need = n - got;
              if (b.length > need) {
                chunks.push(b.subarray(0, need));
                pending = b.subarray(need);
                got += need;
              } else {
                chunks.push(b);
                got += b.length;
              }
            }
            const raw = chunks.length === 1 ? chunks[0] : Buffer.concat(chunks, n);
            return cipherShare.update(raw);
          };

          const numParts = Math.ceil(fSize / PART_SIZE);
          const novasPartes = [];
          let sentArq = 0;
          for (let p = 0; p < numParts; p++) {
            const pLen = Math.min(PART_SIZE, fSize - sentArq);
            const pName = `${crypto.randomBytes(5).toString('hex')}.p${String(p + 1).padStart(3, '0')}.tds`;
            const r = await this.tg.uploadStreamPart(readExact, pLen, pName, '🔗 Passe TeleDisco MRM', (frac) => {
              this._prog = {
                etapa: `Preparando passe (${idxArq + 1}/${arquivos.length}): ${baseOf(rel)}`,
                done: globalDone + sentArq + Math.round(frac * pLen),
                total: bytes,
              };
              this.e._emit();
            }, channelRef, ramKB);
            sentArq += pLen;
            novasPartes.push({ msgId: r.msgId, size: pLen });
          }
          globalDone += fSize;
          itensPasse.push({ rel, size: fSize, iv: fIv.toString('hex'), parts: novasPartes });
        }

        const coreObj = {
          v: 1,
          nome,
          isDir,
          bytes,
          expiresAt,
          inviteHash: ch.inviteHash,
          shareKey: shareKey.toString('hex'),
          itens: itensPasse,
        };
        const comprimido = zlib.deflateRawSync(Buffer.from(JSON.stringify(coreObj), 'utf8'));
        let envelope;
        if (pinClean) {
          const pSalt = crypto.randomBytes(16);
          const pIv = crypto.randomBytes(12);
          const pKey = crypto.scryptSync(pinClean, pSalt, 32);
          const gcm = crypto.createCipheriv('aes-256-gcm', pKey, pIv);
          const ct = Buffer.concat([gcm.update(comprimido), gcm.final()]);
          const tag = gcm.getAuthTag();
          envelope = { p: 1, s: pSalt.toString('base64url'), i: pIv.toString('base64url'), t: tag.toString('base64url'), d: ct.toString('base64url') };
        } else {
          envelope = { p: 0, d: comprimido.toString('base64url') };
        }
        const codigoTdShare = 'TDSHARE1:' + Buffer.from(JSON.stringify(envelope), 'utf8').toString('base64url');

        const registro = {
          id,
          modo: 'tdshare',
          origem,
          path: node.path,
          nome,
          isDir,
          bytes,
          totalItens: arquivos.length,
          criadoEm: Date.now(),
          expiresAt,
          maxDownloads: maxDl,
          downloads: 0,
          pinHash: pinData ? pinData.hash : null,
          channelRef,
          codigoTdShare,
          privacidade: 'estrito',
          exposicao: 'Oculta IP',
        };
        this.partilhas.set(id, registro);
        this._salvar();
        this.log(`Passe TeleDisco criado para "${nome}" (funciona mesmo com seu PC desligado).`);
        return this.info().ativas.find((x) => x.id === id);
      } catch (e) {
        if (channelRef) await this.tg.apagarCanalPartilha(channelRef).catch(() => {});
        throw e;
      } finally {
        this._criandoPasse = false;
        this._prog = null;
        this.e._emit();
      }
    }

    // Novos modos de streaming E2EE
    if (['libp2p', 'ipfs', 'dht', 'zeronet'].includes(modo)) {
      if (pinClean) throw new Error('PIN disponível apenas em Link Direto Web e Passe TeleDisco.');
      validarPrivacidade({ protocolo: modo, privacidade: priv, config: this.e.config, tunnelModo });

      this._prog = { etapa: `Empacotando "${nome}" em chunks E2EE (${normalizarChunkMB(this.e.config.chunksMB)} MB)...`, done: 0, total: bytes };
      this.e._emit();

      const streamDir = path.join(this.dataDir, 'streams', id);
      const key = crypto.randomBytes(32);
      const manifest = await empacotarStream({
        dir: streamDir,
        nome,
        isDir,
        itens: arquivos.map(({ rel, node }) => ({ rel, size: Number(node.size) || 0 })),
        abrirItem: (it) => {
          const arq = arquivos.find((a) => a.rel === it.rel);
          return arq ? this._lerItem(arq.node, 0, it.size - 1) : (async function* () {})();
        },
        chunkMB: normalizarChunkMB(this.e.config.chunksMB),
        key,
        onProgress: (p) => { this._prog = p; this.e._emit(); },
        signal: { aborted: false },
      });

      const { link, descriptor, exposicao: exp, parar } = await this.transportes.publicarStream({
        protocolo: modo,
        shareId: id,
        nome,
        streamDir,
        manifest,
        key,
        privacidade: priv,
        tunnelModo,
      });

      const registro = {
        id,
        modo,
        protocolo: modo,
        origem,
        privacidade: priv,
        exposicao: exp.exposicao,
        link,
        descriptor,
        shareId: id,
        streamDir,
        nome,
        isDir,
        bytes,
        totalItens: arquivos.length,
        criadoEm: Date.now(),
        expiresAt,
        maxDownloads: maxDl,
        downloads: 0,
        pinHash: pinData ? pinData.hash : null,
        tunelModo: tunnelModo,
        e2e: true,
        hasKey: false, // chave só no link #k=, não persistida
      };
      this.partilhas.set(id, registro);
      this._salvar();
      this.log(`Partilha ${modo} criada para "${nome}" (${exp.exposicao}). Link: ${link}`);
      this.e._emit();
      return this.info().ativas.find((x) => x.id === id);
    }

    throw new Error('Modo de partilha desconhecido: ' + modo);
  }

  /** Recebe e baixa um Passe TeleDisco (TDSHARE1:... ou arquivo .tdshare) enviado por um amigo. */
  async receberPasse({ codigo, pin = '', destinoModo = 'pc', pastaLocal = '' }) {
    if (!this.tg || !this.tg.peer) throw new Error('Conecte ao Telegram primeiro.');
    let raw = String(codigo || '').trim();
    if (!raw) throw new Error('Cole o código TDSHARE1:... ou carregue um arquivo .tdshare.');
    if (!raw.startsWith('TDSHARE1:')) throw new Error('Código ou arquivo .tdshare inválido.');

    let envelope;
    try {
      envelope = JSON.parse(Buffer.from(raw.slice('TDSHARE1:'.length), 'base64url').toString('utf8'));
    } catch {
      throw new Error('Formato do passe .tdshare corrompido.');
    }

    let comprimido;
    if (envelope.p === 1) {
      if (!pin) throw new Error('Esta partilha é protegida por PIN/senha. Digite o PIN informado pelo seu amigo.');
      try {
        const pKey = crypto.scryptSync(String(pin).trim(), Buffer.from(envelope.s, 'base64url'), 32);
        const gcm = crypto.createDecipheriv('aes-256-gcm', pKey, Buffer.from(envelope.i, 'base64url'));
        gcm.setAuthTag(Buffer.from(envelope.t, 'base64url'));
        comprimido = Buffer.concat([gcm.update(Buffer.from(envelope.d, 'base64url')), gcm.final()]);
      } catch {
        throw new Error('PIN / senha incorreta para este Passe TeleDisco.');
      }
    } else {
      comprimido = Buffer.from(envelope.d, 'base64url');
    }

    const dados = JSON.parse(zlib.inflateRawSync(comprimido).toString('utf8'));
    if (dados.expiresAt && Date.now() >= dados.expiresAt) {
      throw new Error('Este Passe TeleDisco já expirou.');
    }

    this._prog = { etapa: `Acessando partilha "${dados.nome}"...`, done: 0, total: dados.bytes || 0 };
    this.e._emit();

    let chRef;
    try {
      chRef = await this.tg.entrarCanalPartilha(dados.inviteHash);
    } catch (e) {
      this._prog = null;
      this.e._emit();
      throw new Error('Esta partilha foi revogada, atingiu o limite ou expirou no Telegram.');
    }

    const shareKey = Buffer.from(dados.shareKey, 'hex');
    let globalDone = 0;
    try {
      if (destinoModo === 'unidade') {
        // Salva na própria unidade TeleDisco em /Recebidos/<nome>
        const pastaBase = dados.isDir ? `/Recebidos/${dados.nome}` : '/Recebidos';
        this.index.mkdirp(pastaBase, true);
        const ramKB = Math.max(512, Math.min(2097152, Number(this.e.config.ramUploadKB) || 131072));
        for (let idx = 0; idx < dados.itens.length; idx++) {
          const it = dados.itens[idx];
          const destPath = norm(`${pastaBase}/${it.rel}`);
          this.index.mkdirp(path.posix.dirname(destPath), true);
          if (!it.size || !it.parts.length) {
            this.index.putFile(destPath, { size: 0, parts: [] });
            continue;
          }
          const decipher = criarTransformCripto(shareKey, { alg: 'aes-256-ctr', iv: it.iv }, 0);
          const tg = this.tg;
          async function* lerRemoto() {
            for (const pt of it.parts) {
              for await (const b of tg.readRange({ msgId: pt.msgId, size: pt.size, chat: chRef }, 0, pt.size - 1)) {
                yield decipher.update(b);
              }
            }
          }
          const gen = lerRemoto()[Symbol.asyncIterator]();
          let pend = Buffer.alloc(0);
          const readExact = async (n) => {
            const cks = []; let got = 0;
            if (pend.length) {
              if (pend.length >= n) { const o = pend.subarray(0, n); pend = pend.subarray(n); return o; }
              cks.push(pend); got += pend.length; pend = Buffer.alloc(0);
            }
            while (got < n) {
              const { value, done } = await gen.next();
              if (done) throw new Error('Transferência incompleta.');
              const b = Buffer.isBuffer(value) ? value : Buffer.from(value);
              const need = n - got;
              if (b.length > need) { cks.push(b.subarray(0, need)); pend = b.subarray(need); got += need; }
              else { cks.push(b); got += b.length; }
            }
            return cks.length === 1 ? cks[0] : Buffer.concat(cks, n);
          };
          const refMeu = await this.e.pastas.canalPara(destPath);
          const numP = Math.ceil(it.size / PART_SIZE);
          const minhasPartes = [];
          let sent = 0;
          for (let p = 0; p < numP; p++) {
            const pLen = Math.min(PART_SIZE, it.size - sent);
            const pName = numP > 1 ? `${baseOf(destPath)}.parte${String(p + 1).padStart(3, '0')}` : baseOf(destPath);
            const r = await this.tg.uploadStreamPart(readExact, pLen, pName, `📁 ${destPath}`, (frac) => {
              this._prog = { etapa: `Importando (${idx + 1}/${dados.itens.length}): ${baseOf(it.rel)}`, done: globalDone + sent + Math.round(frac * pLen), total: dados.bytes };
              this.e._emit();
            }, refMeu, ramKB);
            sent += pLen;
            minhasPartes.push(refMeu ? { msgId: r.msgId, size: pLen, chat: refMeu, dono: true } : { msgId: r.msgId, size: pLen });
          }
          globalDone += it.size;
          this.index.putFile(destPath, { size: it.size, parts: minhasPartes });
        }
        // Sai do canal temporário do amigo após copiar para sua própria conta
        await this.tg.sairCanalPartilha(chRef).catch(() => {});
        this.log(`Partilha "${dados.nome}" importada para ${pastaBase} na unidade.`);
        return { modo: 'unidade', destino: pastaBase, totalArquivos: dados.itens.length };
      }

      // Salva direto numa pasta local do computador
      const baseLocal = dados.isDir ? path.join(pastaLocal, dados.nome.replace(/[<>:"/\\|?*\x00-\x1f]/g, '_')) : pastaLocal;
      fs.mkdirSync(baseLocal, { recursive: true });
      for (let idx = 0; idx < dados.itens.length; idx++) {
        const it = dados.itens[idx];
        const relSafe = it.rel.split('/').map((s) => s.replace(/[<>:"/\\|?*\x00-\x1f]/g, '_') || 'item').join(path.sep);
        const outFile = path.join(baseLocal, relSafe);
        fs.mkdirSync(path.dirname(outFile), { recursive: true });
        if (!it.size || !it.parts.length) {
          fs.writeFileSync(outFile, '');
          continue;
        }
        const decipher = criarTransformCripto(shareKey, { alg: 'aes-256-ctr', iv: it.iv }, 0);
        const ws = fs.createWriteStream(outFile);
        try {
          for (const pt of it.parts) {
            for await (const b of this.tg.readRange({ msgId: pt.msgId, size: pt.size, chat: chRef }, 0, pt.size - 1)) {
              const plain = decipher.update(b);
              globalDone += plain.length;
              this._prog = { etapa: `Baixando (${idx + 1}/${dados.itens.length}): ${baseOf(it.rel)}`, done: globalDone, total: dados.bytes };
              this.e._emit();
              if (!ws.write(plain)) await new Promise((r) => ws.once('drain', r));
            }
          }
          await new Promise((r, rej) => { ws.on('error', rej); ws.end(r); });
        } catch (e) {
          ws.destroy();
          throw e;
        }
      }
      await this.tg.sairCanalPartilha(chRef).catch(() => {});
      this.log(`Partilha "${dados.nome}" salva em ${baseLocal}.`);
      return { modo: 'pc', destino: baseLocal, totalArquivos: dados.itens.length };
    } finally {
      this._prog = null;
      this.e._emit();
    }
  }

  _garantirWt() {
    if (this._wtClient) return this._wtClient;
    const WebTorrent = require('webtorrent');
    const c = new WebTorrent({ dht: true, lsd: true, webSeeds: false });
    c.on('error', (err) => this.log('Erro WebTorrent:', err.message));
    this._wtClient = c;
    return c;
  }

  _iniciarSeedTorrent(id, targetPath, nome) {
    const client = this._garantirWt();
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('Tempo esgotado ao gerar o torrent.')), 60000);
      try {
        client.seed(targetPath, { name: nome, announce: TORRENT_TRACKERS }, (torrent) => {
          clearTimeout(timer);
          this._torrentsAtivos.set(id, torrent);
          torrent.on('error', (e) => this.log(`Erro no torrent "${nome}":`, e.message));
          torrent.on('wire', () => this.e._emit());
          resolve({
            magnetURI: torrent.magnetURI,
            infoHash: torrent.infoHash,
            torrentFileB64: torrent.torrentFile ? Buffer.from(torrent.torrentFile).toString('base64') : null,
          });
        });
      } catch (e) {
        clearTimeout(timer);
        reject(e);
      }
    });
  }

  obterTorrentBuffer(id) {
    const s = this.partilhas.get(id);
    if (!s || !s.torrentFileB64) throw new Error('Arquivo .torrent não disponível para esta partilha.');
    return { nome: s.nome || 'partilha', buffer: Buffer.from(s.torrentFileB64, 'base64') };
  }

  async receberTorrent({ fonte, pastaLocal }) {
    const src = String(fonte || '').trim();
    if (!src) throw new Error('Cole um link Magnet ou escolha um arquivo .torrent.');
    const dest = pastaLocal || path.join(os.homedir(), 'Downloads', 'TeleDisco-Torrents');
    fs.mkdirSync(dest, { recursive: true });
    const client = this._garantirWt();
    this._prog = { etapa: 'Conectando aos peers do Torrent...', done: 0, total: 0 };
    this.e._emit();
    try {
      const torrentInput = src.startsWith('magnet:') ? src : fs.readFileSync(src);
      const res = await new Promise((resolve, reject) => {
        const tor = client.add(torrentInput, { path: dest });
        let lastEmit = 0;
        tor.on('download', () => {
          const agora = Date.now();
          if (agora - lastEmit > 350) {
            lastEmit = agora;
            this._prog = { etapa: `Baixando Torrent: ${tor.name || '...'}`, done: tor.downloaded, total: tor.length || 0 };
            this.e._emit();
          }
        });
        tor.on('done', () => resolve({ nome: tor.name, pasta: dest, bytes: tor.length }));
        tor.on('error', reject);
      });
      this.log(`Torrent concluído em "${res.pasta}" (${res.nome}).`);
      return res;
    } finally {
      this._prog = null;
      this.e._emit();
    }
  }

  _portaLivreLocal() {
    return new Promise((resolve, reject) => {
      const srv = net.createServer();
      srv.unref();
      srv.on('error', reject);
      srv.listen(0, '127.0.0.1', () => {
        const addr = srv.address();
        const port = addr && typeof addr === 'object' ? addr.port : 0;
        srv.close(() => resolve(port));
      });
    });
  }

  async _garantirTorCliente() {
    if (this._torClient && this._torClient.proc && !this._torClient.proc.killed && this._torClient.proc.exitCode === null) {
      return this._torClient.port;
    }
    if (this._torClientPromise) return this._torClientPromise;

    this._torClientPromise = (async () => {
      const torExe = this.torPath && fs.existsSync(this.torPath) ? this.torPath : null;
      if (!torExe) throw new Error('Tor (tor.exe) não encontrado em vendor/tor.');

      const socksPort = await this._portaLivreLocal();
      if (!socksPort) throw new Error('Não foi possível alocar porta local para o cliente Tor.');

      const torBase = path.join(this.dataDir, 'tor-client');
      const torData = path.join(torBase, 'data');
      fs.mkdirSync(torBase, { recursive: true });
      const torrc = path.join(torBase, 'torrc');
      const q = (p) => `"${String(p).replace(/\\/g, '\\\\')}"`;
      fs.writeFileSync(torrc, [
        `DataDirectory ${q(torData)}`,
        `SocksPort 127.0.0.1:${socksPort}`,
      ].join('\r\n'), 'utf8');

      return new Promise((resolve, reject) => {
        let proc;
        try {
          proc = spawn(torExe, ['-f', torrc], { windowsHide: true, stdio: ['ignore', 'pipe', 'pipe'] });
        } catch (e) {
          return reject(new Error(`Erro ao iniciar Tor: ${e.message}`));
        }

        let terminado = false;
        let lastLogs = '';
        const concluir = (err, portOk) => {
          if (terminado) return;
          terminado = true;
          clearTimeout(timer);
          if (err) {
            try { proc.kill(); } catch {}
            return reject(err);
          }
          this._torClient = { port: portOk, proc };
          resolve(portOk);
        };

        const timer = setTimeout(() => {
          concluir(new Error('O Tor demorou demais para conectar.' + (lastLogs ? ' ' + lastLogs.slice(-180) : '')));
        }, 60000);

        const onOut = (chunk) => {
          const txt = chunk.toString('utf8');
          lastLogs = (lastLogs + txt).slice(-1200);
          if (/Bootstrapped 100%/i.test(txt) && !terminado) {
            concluir(null, socksPort);
          }
        };

        if (proc.stdout) { proc.stdout.on('data', onOut); proc.stdout.on('error', () => {}); }
        if (proc.stderr) { proc.stderr.on('data', onOut); proc.stderr.on('error', () => {}); }
        proc.on('error', (e) => concluir(new Error(`Falha ao executar Tor: ${e.message}`)));
        proc.on('exit', (code) => {
          if (this._torClient && this._torClient.proc === proc) this._torClient = null;
          if (!terminado) concluir(new Error(`Tor encerrou antes de conectar (código ${code}).`));
        });
      });
    })();

    try {
      return await this._torClientPromise;
    } finally {
      this._torClientPromise = null;
    }
  }

  _httpTorRequest({ socksPort, urlStr, method = 'GET', headers = {}, body = null, timeoutMs = 60000 }) {
    const { SocksClient } = require('socks');
    const u = new URL(urlStr);
    const mod = u.protocol === 'https:' ? https : http;
    const destPort = Number(u.port) || (u.protocol === 'https:' ? 443 : 80);

    return new Promise((resolve, reject) => {
      const req = mod.request({
        protocol: u.protocol,
        hostname: u.hostname,
        port: destPort,
        path: u.pathname + u.search,
        method,
        headers: {
          Host: u.host,
          'User-Agent': 'TeleDisco-MRM/1.3',
          ...headers,
        },
        createConnection: (_opts, cb) => {
          SocksClient.createConnection({
            proxy: { host: '127.0.0.1', port: socksPort, type: 5 },
            command: 'connect',
            destination: { host: u.hostname, port: destPort },
            timeout: timeoutMs,
          }).then((info) => cb(null, info.socket)).catch((err) => cb(err));
        },
      }, (res) => resolve({ status: res.statusCode || 0, headers: res.headers, res, req }));

      req.setTimeout(timeoutMs, () => req.destroy(new Error('Tempo esgotado ao comunicar com o endereço .onion.')));
      req.on('error', reject);
      if (body) req.write(body);
      req.end();
    });
  }

  _lerCorpoHttp(res, maxBytes = 2 * 1024 * 1024) {
    return new Promise((resolve, reject) => {
      const chunks = [];
      let total = 0;
      res.on('data', (c) => {
        total += c.length;
        if (total <= maxBytes) chunks.push(c);
      });
      res.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
      res.on('error', reject);
    });
  }

  _nomeArquivoDeHeaders(headers, urlFallback) {
    const cd = String(headers['content-disposition'] || '');
    const mUtf = cd.match(/filename\*\s*=\s*UTF-8''([^;]+)/i);
    if (mUtf) {
      try { return path.basename(decodeURIComponent(mUtf[1].trim())); } catch {}
    }
    const mAscii = cd.match(/filename\s*=\s*"([^"]+)"|filename\s*=\s*([^;\s]+)/i);
    if (mAscii) {
      const raw = (mAscii[1] || mAscii[2] || '').trim();
      if (raw) return path.basename(raw);
    }
    try {
      const u = new URL(urlFallback);
      const base = path.basename(decodeURIComponent(u.pathname));
      if (base && base !== 'dl' && base !== 'zip') return base;
    } catch {}
    return `partilha-onion-${Date.now()}.bin`;
  }

  _caminhoUnicoLocal(pasta, nome) {
    const limpo = String(nome || 'arquivo.bin').replace(/[<>:"/\\|?*\x00-\x1f]/g, '_').trim() || 'arquivo.bin';
    const ext = path.extname(limpo);
    const stem = ext ? limpo.slice(0, -ext.length) : limpo;
    let cand = path.join(pasta, limpo);
    let idx = 1;
    while (fs.existsSync(cand)) {
      cand = path.join(pasta, `${stem} (${idx})${ext}`);
      idx++;
    }
    return cand;
  }

  async receberOnion({ url, pin, pastaLocal }) {
    let raw = String(url || '').trim();
    if (!raw) throw new Error('Cole um link .onion para baixar.');
    if (!/^https?:\/\//i.test(raw)) raw = 'http://' + raw;
    let u;
    try { u = new URL(raw); } catch { throw new Error('Link .onion inválido.'); }
    if (!u.hostname.toLowerCase().endsWith('.onion')) {
      throw new Error('O endereço informado não termina em .onion.');
    }

    const dest = pastaLocal || path.join(os.homedir(), 'Downloads', 'TeleDisco-Cebola');
    fs.mkdirSync(dest, { recursive: true });

    this._prog = { etapa: 'Conectando à rede Tor (Cebola)...', done: 0, total: 0 };
    this.e._emit();

    try {
      const socksPort = await this._garantirTorCliente();
      this._prog = { etapa: 'Acedendo ao endereço .onion...', done: 0, total: 0 };
      this.e._emit();

      let cookie = '';
      let resp = await this._httpTorRequest({ socksPort, urlStr: u.origin + u.pathname + u.search });
      let ctype = String(resp.headers['content-type'] || '').toLowerCase();

      if (ctype.includes('text/html')) {
        let html = await this._lerCorpoHttp(resp.res);
        if (resp.status === 410 || /Link expirado ou revogado/i.test(html)) {
          throw new Error('Esta partilha .onion expirou, foi revogada ou está indisponível.');
        }

        if (/\/unlock/i.test(html) && /name=["']pin["']/i.test(html)) {
          const pinLimpo = String(pin || '').trim();
          if (!pinLimpo) throw new Error('Esta partilha está protegida por PIN. Digite o PIN / senha e tente novamente.');
          const mAct = html.match(/action=["']([^"']*\/unlock)["']/i);
          const unlockUrl = mAct ? new URL(mAct[1], u.origin).toString() : `${u.origin}${u.pathname.replace(/\/$/, '')}/unlock`;
          const body = new URLSearchParams({ pin: pinLimpo }).toString();

          this._prog = { etapa: 'Verificando PIN na partilha .onion...', done: 0, total: 0 };
          this.e._emit();

          const rUnlock = await this._httpTorRequest({
            socksPort,
            urlStr: unlockUrl,
            method: 'POST',
            headers: { 'Content-Type': 'application/x-www-form-urlencoded', 'Content-Length': Buffer.byteLength(body) },
            body,
          });
          await this._lerCorpoHttp(rUnlock.res).catch(() => '');

          const setCookies = [].concat(rUnlock.headers['set-cookie'] || []);
          const tdCookie = setCookies.map((c) => String(c).split(';')[0]).find((c) => c.startsWith('tdpin_'));
          if (!tdCookie || (rUnlock.status !== 303 && rUnlock.status !== 302)) {
            throw new Error('PIN ou senha incorreta.');
          }
          cookie = tdCookie;

          resp = await this._httpTorRequest({
            socksPort,
            urlStr: u.origin + u.pathname + u.search,
            headers: { Cookie: cookie },
          });
          ctype = String(resp.headers['content-type'] || '').toLowerCase();
          if (ctype.includes('text/html')) html = await this._lerCorpoHttp(resp.res);
        }

        if (ctype.includes('text/html')) {
          if (resp.status === 410 || /Link expirado ou revogado/i.test(html)) {
            throw new Error('Esta partilha .onion expirou, foi revogada ou está indisponível.');
          }
          const mZip = html.match(/href=["']([^"']*\/s\/[^"']+\/zip[^"']*)["']/i);
          const mDl = html.match(/href=["']([^"']*\/s\/[^"']+\/dl(?:\?[^"']*)?)["']/i);
          const chosen = mZip ? mZip[1] : (mDl ? mDl[1] : null);
          if (!chosen) {
            throw new Error('Não foi possível localizar o link de download nesta página .onion.');
          }
          const dlUrl = new URL(chosen.replace(/&amp;/g, '&'), u.origin).toString();
          resp = await this._httpTorRequest({
            socksPort,
            urlStr: dlUrl,
            headers: cookie ? { Cookie: cookie } : {},
            timeoutMs: 120000,
          });
        }
      }

      if (resp.status >= 400) {
        resp.res.resume();
        throw new Error(`Servidor .onion retornou erro HTTP ${resp.status}.`);
      }

      const nomeArq = this._nomeArquivoDeHeaders(resp.headers, u.toString());
      const caminhoFinal = this._caminhoUnicoLocal(dest, nomeArq);
      const tmpPath = `${caminhoFinal}.tdpart`;
      const total = Number(resp.headers['content-length'] || 0) || 0;
      let done = 0;
      let lastEmit = 0;

      this._prog = { etapa: `Baixando via Tor: ${path.basename(caminhoFinal)}`, done: 0, total };
      this.e._emit();

      await new Promise((resolve, reject) => {
        const ws = fs.createWriteStream(tmpPath);
        let finalizado = false;
        const falhar = (err) => {
          if (finalizado) return;
          finalizado = true;
          try { ws.destroy(); } catch {}
          try { fs.unlinkSync(tmpPath); } catch {}
          reject(err);
        };
        resp.res.on('data', (chunk) => {
          done += chunk.length;
          const agora = Date.now();
          if (agora - lastEmit > 300) {
            lastEmit = agora;
            this._prog = { etapa: `Baixando via Tor: ${path.basename(caminhoFinal)}`, done, total };
            this.e._emit();
          }
        });
        resp.res.on('error', falhar);
        ws.on('error', falhar);
        ws.on('finish', () => {
          if (finalizado) return;
          finalizado = true;
          resolve();
        });
        resp.res.pipe(ws);
      });

      fs.renameSync(tmpPath, caminhoFinal);
      this.log(`Download .onion concluído: "${caminhoFinal}" (${done} bytes).`);
      return { nome: path.basename(caminhoFinal), pasta: dest, caminho: caminhoFinal, bytes: done };
    } finally {
      this._prog = null;
      this.e._emit();
    }
  }

  // ==================== Recebimento unificado e gerenciamento de transferências ====================
  async avaliarLink(texto) {
    return avaliarLink(texto, this.e.config);
  }

  async receberLink({ texto, pin = '', destinoModo = 'pc', pastaLocal = '' }) {
    const a = analisarLink(texto);
    if (a.protocolo === 'desconhecido') throw new Error('Link não reconhecido. Formatos aceitos: TDSHARE1:, magnet:/tddht (magnet sem tracker), .onion, .i2p, tdlp2p:, tdipfs:/CID, tdzero: ou arquivo .torrent.');
    const cfg = this.e.config;
    const priv = normalizarModoPrivacidade(cfg.privacidadePadrao);
    const tunnelModo = cfg.tunnelModo || 'auto';

    // Delega para métodos existentes
    if (a.protocolo === 'tdshare') return this.receberPasse({ codigo: texto, pin, destinoModo, pastaLocal });
    if (a.protocolo === 'tor') return this.receberOnion({ url: a.descriptor.url, pin, pastaLocal });
    if (a.protocolo === 'torrent' && !a.stream) return this.receberTorrent({ fonte: a.descriptor.magnet || a.descriptor.arquivo, pastaLocal });

    // Novos protocolos de stream E2EE: libp2p, ipfs, dht, torrent (stream), zeronet, i2p
    const key = extrairChaveDeLink(texto);
    if (!key) throw new Error('Link sem chave #k= de descriptografia. Peça ao remetente o link completo.');

    // Valida privacidade para o receptor
    const regra = validarPrivacidade({ protocolo: a.protocolo, privacidade: priv, config: cfg, tunnelModo });
    if (regra.exposicao === 'Expõe IP' && priv === 'estrito') {
      throw new Error(`Modo Estrito (Ocultar IP) não permite receber via ${a.protocolo.toUpperCase()} (expõe IP). Mude para o modo Direto nas configurações.`);
    }

    const transferId = crypto.randomBytes(8).toString('hex');
    const workDir = path.join(this.dataDir, 'transfers', transferId);
    fs.mkdirSync(workDir, { recursive: true });

    const transfer = {
      id: transferId,
      tipo: 'receber',
      protocolo: a.protocolo,
      link: texto,
      keyB64: key.toString('base64'),
      nome: a.descriptor?.shareId || a.descriptor?.cid || a.descriptor?.infoHash || 'stream',
      bytes: 0,
      total: 0,
      estado: 'ativa',
      etapa: 'Conectando...',
      done: 0,
      velocidade: 0,
      criadoEm: Date.now(),
      atualizadoEm: Date.now(),
      destino: destinoModo,
      pastaLocal,
      pastaFinal: null,
      erro: null,
      expõeIp: regra.exposicao === 'Expõe IP',
      privacidade: priv,
      _abort: new AbortController(),
    };
    this._transferencias.set(transferId, transfer);
    this._salvarTransferencias();
    this.e._emit();

    this._executarTransferencia(transferId, a, key, workDir).catch((e) => {
      const t = this._transferencias.get(transferId);
      if (t) { t.estado = 'erro'; t.erro = e.message || String(e); t.atualizadoEm = Date.now(); this._salvarTransferencias(); this.e._emit(); }
    });

    return { id: transferId, estado: 'ativa' };
  }

  async _executarTransferencia(transferId, analise, key, workDir) {
    const t = this._transferencias.get(transferId);
    if (!t) return;
    const { protocolo, descriptor } = analise;

    try {
      t.etapa = `Obtendo manifesto (${protocolo})...`;
      t.atualizadoEm = Date.now();
      this.e._emit();

      const fonte = await this.transportes.abrirFonte({ protocolo, descriptor, signal: t._abort.signal, onProgress: (p) => {
        t.etapa = p.etapa; t.done = p.done; t.total = p.total; t.velocidade = p.velocidade || 0; t.atualizadoEm = Date.now(); this.e._emit();
      }, workDir });

      const manifest = normalizarManifest(fonte.manifest);
      t.total = manifest.totalBytes;
      t.bytes = manifest.totalBytes;
      t.nome = manifest.meta?.nome || t.nome;
      t.atualizadoEm = Date.now();
      this.e._emit();

      // Baixa chunks faltantes
      const chunksDir = path.join(workDir, 'chunks');
      fs.mkdirSync(chunksDir, { recursive: true });

      let lastEmit = 0;
      for (let i = 0; i < manifest.totalChunks; i++) {
        if (t._abort.signal.aborted) throw erroAborto();
        if (t.estado === 'pausada') {
          t.etapa = 'Pausada';
          t.atualizadoEm = Date.now();
          this.e._emit();
          await new Promise((r) => { const chk = setInterval(() => { const tt = this._transferencias.get(transferId); if (!tt || tt.estado !== 'pausada') { clearInterval(chk); r(); } }, 500); });
          if (t._abort.signal.aborted) throw erroAborto();
        }
        if (t.estado === 'cancelada') throw erroAborto();

        const chunkPath = caminhoChunk(workDir, i);
        const jaTem = await verificarChunkEmDisco(workDir, i, key, manifest);
        if (!jaTem) {
          t.etapa = `Baixando chunk ${i + 1}/${manifest.totalChunks}...`;
          const buf = await fonte.fetchChunk(i, t._abort.signal);
          await fs.promises.writeFile(chunkPath, buf);
          // Verifica integridade
          await verificarChunkEmDisco(workDir, i, key, manifest);
        }
        t.done += tamanhoChunkPlano(manifest, i);
        const agora = Date.now();
        if (agora - lastEmit > 250 || i === manifest.totalChunks - 1) {
          lastEmit = agora;
          t.velocidade = t.done / Math.max(1, (agora - t.criadoEm) / 1000);
          t.atualizadoEm = agora;
          this.e._emit();
        }
      }

      // Extrai para destino final
      t.etapa = 'Extraindo arquivos...';
      t.atualizadoEm = Date.now();
      this.e._emit();

      const destinoFinal = t.destino === 'unidade' ? null : (t.pastaLocal || path.join(os.homedir(), 'Downloads', 'TeleDisco-Recebidos'));
      if (destinoFinal) fs.mkdirSync(destinoFinal, { recursive: true });

      const res = await extrairStream({
        dir: workDir,
        key,
        manifest,
        destino: destinoFinal || '/tmp', // se unidade, extrai para temp e importa depois
        onProgress: (p) => { t.etapa = p.etapa; t.done = p.done; t.atualizadoEm = Date.now(); this.e._emit(); },
        signal: t._abort.signal,
      });

      t.pastaFinal = res.destinoBase;
      t.estado = 'concluida';
      t.etapa = 'Concluído';
      t.done = t.total;
      t.atualizadoEm = Date.now();
      this._salvarTransferencias();
      this.e._emit();

      // Se destino for unidade, importar (simplificado: apenas notifica)
      if (t.destino === 'unidade') {
        // TODO: implementar importação para unidade se necessário
      }
    } catch (e) {
      if (e.name === 'AbortError' || e.code === 'ABORT_ERR') {
        t.estado = t.estado === 'pausada' ? 'pausada' : 'cancelada';
      } else {
        t.estado = 'erro';
        t.erro = e.message || String(e);
      }
      t.atualizadoEm = Date.now();
      this._salvarTransferencias();
      this.e._emit();
      throw e;
    }
  }

  listarTransferencias() {
    return this._listarTransferenciasInfo();
  }

  pausarTransferencia(id) {
    const t = this._transferencias.get(id);
    if (!t || !['ativa'].includes(t.estado)) return false;
    t.estado = 'pausada';
    t.atualizadoEm = Date.now();
    this._salvarTransferencias();
    this.e._emit();
    return true;
  }

  retomarTransferencia(id) {
    const t = this._transferencias.get(id);
    if (!t || !['pausada'].includes(t.estado)) return false;
    t.estado = 'ativa';
    t.atualizadoEm = Date.now();
    this._salvarTransferencias();
    this.e._emit();
    // Re-inicia o loop de download
    const a = analisarLink(t.link);
    const key = extrairChaveDeLink(t.link);
    if (!key) return false;
    const workDir = path.join(this.dataDir, 'transfers', id);
    this._executarTransferencia(id, a, key, workDir).catch(() => {});
    return true;
  }

  cancelarTransferencia(id) {
    const t = this._transferencias.get(id);
    if (!t || ['concluida', 'cancelada', 'erro'].includes(t.estado)) return false;
    t.estado = 'cancelada';
    t._abort.abort();
    t.atualizadoEm = Date.now();
    this._salvarTransferencias();
    this.e._emit();
    return true;
  }

  removerTransferencia(id) {
    const t = this._transferencias.get(id);
    if (!t) return false;
    if (['ativa', 'pausada'].includes(t.estado)) {
      t._abort.abort();
    }
    // Limpa pasta de trabalho
    const workDir = path.join(this.dataDir, 'transfers', id);
    if (fs.existsSync(workDir)) {
      try { fs.rmSync(workDir, { recursive: true, force: true }); } catch {}
    }
    this._transferencias.delete(id);
    this._salvarTransferencias();
    this.e._emit();
    return true;
  }

  abrirPastaTransferencia(id) {
    const t = this._transferencias.get(id);
    if (!t || !t.pastaFinal) return null;
    return t.pastaFinal;
  }

  // Configurações
  aplicarPrivacidade({ privacidade }) {
    const modo = normalizarModoPrivacidade(privacidade);
    this.e.config.privacidadePadrao = modo;
    this.e.saveConfig(this.e.config);
    return this.info();
  }

  async configurarProxy({ ativo, host, porta, forcarTcp, killSwitch }) {
    if (ativo !== undefined) this.e.config.socksAtivo = !!ativo;
    if (host !== undefined) this.e.config.socksHost = String(host || '127.0.0.1').trim() || '127.0.0.1';
    if (porta !== undefined) this.e.config.socksPort = parseInt(porta, 10) || 40000;
    if (forcarTcp !== undefined) this.e.config.socksForcarTcp = !!forcarTcp;
    if (killSwitch !== undefined) this.e.config.killSwitch = !!killSwitch;
    this.e.saveConfig(this.e.config);
    await this.proxy.verificar();
    return this.info();
  }

  async testarProxy() {
    return this.proxy.verificar();
  }

  configurarNAT({ upnp, pmp, holePunch }) {
    if (upnp !== undefined) this.e.config.natUpnp = !!upnp;
    if (pmp !== undefined) this.e.config.natPmp = !!pmp;
    if (holePunch !== undefined) this.e.config.natHolePunch = !!holePunch;
    this.e.saveConfig(this.e.config);
    return this.info();
  }

  async configurarI2P({ host, porta }) {
    if (host !== undefined) this.e.config.i2pHost = String(host || '127.0.0.1').trim();
    if (porta !== undefined) this.e.config.i2pPort = parseInt(porta, 10) || 7656;
    this.e.saveConfig(this.e.config);
    if (this._i2p) { try { await this._i2p.parar(); } catch {} this._i2p = null; }
    if (this.e.config.i2pHost && this.e.config.i2pPort) {
      const portaLocal = parseInt(this.e.config.i2pPort, 10) || 7656;
      this._i2p = new ClienteI2P(this.e.config.i2pHost, portaLocal, (...a) => this.log(...a));
      await this._i2p.iniciarServico({ portaLocal });
    }
    return this.info();
  }

  configurarStream({ chunksMB, retomadaAuto, bandaKBps, pastaTemp }) {
    if (chunksMB !== undefined) this.e.config.chunksMB = normalizarChunkMB(chunksMB);
    if (retomadaAuto !== undefined) this.e.config.retomadaAuto = !!retomadaAuto;
    if (bandaKBps !== undefined) this.e.config.bandaKBps = Math.max(0, parseInt(bandaKBps, 10));
    if (pastaTemp !== undefined) this.e.config.tempDirCustom = String(pastaTemp || '').trim();
    this.e.saveConfig(this.e.config);
    return this.info();
  }

  configurarTransportes({ libp2pRelay, libp2pRelayOnly, libp2pBootstrap, ipfsApi, ipfsAtravesProxy, zeronetUrl, zeronetSite, zeronetWrapperKey }) {
    if (libp2pRelay !== undefined) this.e.config.libp2pRelay = String(libp2pRelay || '').trim();
    if (libp2pRelayOnly !== undefined) this.e.config.libp2pRelayOnly = !!libp2pRelayOnly;
    if (libp2pBootstrap !== undefined) this.e.config.libp2pBootstrap = String(libp2pBootstrap || '').trim();
    if (ipfsApi !== undefined) this.e.config.ipfsApi = String(ipfsApi || 'http://127.0.0.1:5001').trim();
    if (ipfsAtravesProxy !== undefined) this.e.config.ipfsAtravesProxy = !!ipfsAtravesProxy;
    if (zeronetUrl !== undefined) this.e.config.zeronetUrl = String(zeronetUrl || 'http://127.0.0.1:43110').trim();
    if (zeronetSite !== undefined) this.e.config.zeronetSite = String(zeronetSite || '').trim();
    if (zeronetWrapperKey !== undefined) this.e.config.zeronetWrapperKey = String(zeronetWrapperKey || '').trim();
    this.e.saveConfig(this.e.config);
    return this.info();
  }

  async revogar(id) {
    const s = this.partilhas.get(id);
    if (!s) return false;
    if (s.modo === 'tdshare' && s.channelRef && this.tg && this.tg.peer) {
      await this.tg.apagarCanalPartilha(s.channelRef).catch(() => {});
    }
    if (s.modo === 'torrent') this._pararTorrentShare(s);
    if (['libp2p', 'ipfs', 'dht', 'zeronet'].includes(s.modo)) {
      try { await this.transportes.pararPublicacao(s.modo, s.id); } catch {}
      if (s.streamDir && fs.existsSync(s.streamDir)) {
        try { await fs.promises.rm(s.streamDir, { recursive: true, force: true }); } catch {}
      }
    }
    this.partilhas.delete(id);
    this._salvar();
    this._pararTunelSeOcioso();
    this.log(`Partilha revogada: ${s.nome}`);
    this.e._emit();
    return true;
  }

  async shutdown() {
    clearInterval(this._tLimpeza);
    this._pararTunelAtual();
    if (this._torClient && this._torClient.proc) {
      try { this._torClient.proc.kill(); } catch {}
      this._torClient = null;
    }
    if (this._wtClient) {
      await new Promise((r) => { try { this._wtClient.destroy(() => r()); } catch { r(); } });
      this._wtClient = null;
      this._torrentsAtivos.clear();
    }
    if (this._i2p) { try { await this._i2p.parar(); } catch {} this._i2p = null; }
    await this.transportes.shutdown();
    // Aborta transferências ativas
    for (const t of this._transferencias.values()) {
      if (['ativa', 'pausada'].includes(t.estado)) t._abort.abort();
    }
    this._salvarTransferencias();
    if (this.httpServer) { await new Promise((r) => this.httpServer.close(() => r())); this.httpServer = null; }
  }

  // ==================== Servidor HTTP Público de Partilha P2P ====================
  _ticketPin(s) {
    return crypto.createHmac('sha256', this._secretCookie).update(`${s.id}:${s.pinHash}`).digest('hex').slice(0, 32);
  }

  _autorizadoPin(req, s) {
    if (!s.pinHash) return true;
    const cookie = String(req.headers.cookie || '');
    const esperado = this._ticketPin(s);
    const m = cookie.match(new RegExp(`tdpin_${s.id}=([a-f0-9]+)`));
    return !!(m && m[1] === esperado);
  }

  _registrarDownload(req, s) {
    const ip = String(req.headers['cf-connecting-ip'] || req.socket.remoteAddress || 'anon');
    const chave = `${ip}:${s.id}`;
    const agora = Date.now();
    const ant = this._sessoesDownload.get(chave) || 0;
    if (agora - ant < 60 * 1000) return; // mesma sessão (ex.: vídeo fazendo Range requests) conta como 1 download
    this._sessoesDownload.set(chave, agora);
    s.downloads = (s.downloads || 0) + 1;
    this._salvar();
    this.e._emit();
  }

  async _tratarHttp(req, res) {
    const u = new URL(req.url, 'http://localhost');
    if (u.pathname === '/__ping') {
      res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8', 'Cache-Control': 'no-store' });
      return res.end('TELE_P2P_OK');
    }
    const m = u.pathname.match(/^\/s\/([A-Za-z0-9_-]+)(?:\/(unlock|dl|zip))?$/);
    if (!m) {
      res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
      return res.end('Link inválido.');
    }
    const [, token, acao] = m;
    const s = [...this.partilhas.values()].find((x) => x.modo === 'web' && x.token === token);
    if (!s || this._estaExpirada(s)) {
      if (s) this._verificarExpiradas().catch(() => {});
      return this._responderHtml(res, 410, 'Link expirado ou revogado', `<p class="sub">Esta partilha não está mais disponível (o prazo expirou, o limite de downloads foi atingido ou o remetente revogou o acesso).</p>`);
    }

    if (acao === 'unlock' && req.method === 'POST') {
      const ip = String(req.headers['cf-connecting-ip'] || req.socket.remoteAddress || 'anon') + ':' + s.id;
      const tent = this._tentativasPin.get(ip);
      if (tent && tent.n >= 8 && Date.now() < tent.ate) {
        return this._responderHtml(res, 429, 'Muitas tentativas', '<p class="sub">Aguarde 5 minutos antes de tentar novamente.</p>');
      }
      const body = await new Promise((r) => {
        const c = [];
        let tam = 0;
        let done = false;
        const fin = () => { if (!done) { done = true; r(Buffer.concat(c).toString('utf8')); } };
        req.on('data', (d) => { tam += d.length; if (tam <= 16384) c.push(d); });
        req.on('end', fin);
        req.on('error', fin);
        req.on('close', fin);
      });
      const params = new URLSearchParams(body);
      const pin = params.get('pin') || '';
      if (!verificarPin(pin, s.pinSalt, s.pinHash)) {
        const n = (tent ? tent.n : 0) + 1;
        this._tentativasPin.set(ip, { n, ate: Date.now() + 5 * 60 * 1000 });
        return this._paginaPin(req, res, s, 'PIN ou senha incorreta.');
      }
      this._tentativasPin.delete(ip);
      res.writeHead(303, {
        'Set-Cookie': `tdpin_${s.id}=${this._ticketPin(s)}; Path=/s/${s.token}; HttpOnly; SameSite=Lax`,
        Location: `/s/${s.token}${/^[A-Za-z0-9_-]{20,80}$/.test(params.get('k') || '') ? '#k=' + params.get('k') : ''}`,
      });
      return res.end();
    }

    if (!this._autorizadoPin(req, s)) {
      return this._paginaPin(req, res, s, '');
    }

    if (!acao) return this._paginaPartilha(req, res, s);
    if (acao === 'dl') return this._servirArquivo(req, res, s, u.searchParams.get('i'));
    if (acao === 'zip') return this._servirZipPasta(req, res, s);
  }

  _responderHtml(res, status, titulo, corpo) {
    if (res.destroyed || res.writableEnded) return;
    res.writeHead(status, {
      'Content-Type': 'text/html; charset=utf-8',
      'Cache-Control': 'no-store',
      'X-Content-Type-Options': 'nosniff',
      'X-Frame-Options': 'DENY',
      'Referrer-Policy': 'no-referrer',
    });
    res.end(`<!doctype html><html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${esc(titulo)} — TeleDisco MRM</title>
<style>
:root{--f:#0e1621;--p:#17212b;--p2:#1f2d3b;--b:#253445;--t:#f5f7fa;--s:#8b9eb0;--a:#2aabee;--a2:#229ed9}
*{box-sizing:border-box}body{margin:0;min-height:100vh;background:var(--f);color:var(--t);font:14px/1.5 'Segoe UI',system-ui,sans-serif;display:grid;place-items:center;padding:20px}
.card{width:min(680px,100%);background:var(--p);border:1px solid var(--b);border-radius:18px;padding:24px;display:flex;flex-direction:column;gap:16px;box-shadow:0 18px 50px rgba(0,0,0,.45)}
h1{margin:0;font-size:21px}.sub{margin:0;color:var(--s)}
.badges{display:flex;gap:8px;flex-wrap:wrap}.badge{font-size:12px;background:#2aabee22;color:var(--a);border:1px solid #2aabee55;border-radius:99px;padding:4px 11px;font-weight:600}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;background:linear-gradient(135deg,var(--a),var(--a2));color:#fff;text-decoration:none;border:0;border-radius:10px;padding:11px 18px;font:600 14px 'Segoe UI',sans-serif;cursor:pointer}
.btn.sec{background:var(--p2);border:1px solid var(--b);color:var(--t)}
input{background:var(--f);color:var(--t);border:1px solid var(--b);border-radius:10px;padding:10px 12px;font:inherit;width:100%}
.lista{display:flex;flex-direction:column;gap:6px;max-height:360px;overflow:auto;background:var(--f);border:1px solid var(--b);border-radius:12px;padding:8px}
.item{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:8px 10px;border-radius:9px;background:var(--p)}
.item span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.item small{color:var(--s);white-space:nowrap}
video,audio,img{max-width:100%;border-radius:12px;background:#000}
</style></head><body><div class="card"><h1>${esc(titulo)}</h1>${corpo}<small style="color:var(--s)">Partilhado via <b>TeleDisco MRM</b> (P2P Direto)</small></div></body></html>`);
  }

  _prefixoReq(req) {
    const p = String(req?.headers?.['x-td-prefix'] || '');
    return /^\/h\/[A-Za-z0-9_-]{8,64}$/.test(p) ? p : '';
  }

  _paginaPin(req, res, s, erro) {
    const pfx = this._prefixoReq(req);
    return this._responderHtml(res, 200, `🔒 ${s.nome}`, `
      <p class="sub">Esta partilha está protegida por PIN / senha.</p>
      ${erro ? `<p style="margin:0;color:#ff8a8b">${esc(erro)}</p>` : ''}
      <form method="POST" action="${pfx}/s/${esc(s.token)}/unlock" style="display:flex;flex-direction:column;gap:12px">
        <input type="hidden" name="k" id="hidK">
        <script>document.getElementById('hidK').value=new URLSearchParams(location.hash.slice(1)).get('k')||'';</script>
        <input type="password" name="pin" placeholder="Digite o PIN ou senha" autofocus required>
        <button class="btn" type="submit">Desbloquear partilha</button>
      </form>`);
  }

  _paginaPartilha(req, res, s) {
    const pfx = this._prefixoReq(req);
    let infoArqs;
    try { infoArqs = this._coletarArquivos(s.path, s.origem || 'td'); }
    catch { return this._responderHtml(res, 404, 'Arquivo removido', '<p class="sub">O arquivo original não está mais na unidade do remetente.</p>'); }

    const restDl = s.maxDownloads > 0 ? `${Math.max(0, s.maxDownloads - (s.downloads || 0))} de ${s.maxDownloads} download(s) restantes` : 'Downloads ilimitados';
    const expBadge = s.expiresAt
      ? `<span class="badge" id="relogio" data-exp="${s.expiresAt}">Calculando tempo...</span>`
      : '<span class="badge">Sem prazo de expiração</span>';
    const scriptRelogio = s.expiresAt ? `<script>
      const el=document.getElementById('relogio'),exp=Number(el.dataset.exp);
      const tick=()=>{const d=Math.max(0,exp-Date.now());if(!d){el.textContent='Expirado';location.reload();return;}
      const h=Math.floor(d/3600000),m=Math.floor((d%3600000)/60000),s=Math.floor((d%60000)/1000);
      el.textContent='Expira em '+(h?h+'h ':'')+m+'m '+s+'s';};tick();setInterval(tick,1000);
    </script>` : '';

    if (!infoArqs.isDir) {
      const ext = path.extname(s.nome).toLowerCase();
      let preview = '';
      if (['.mp4', '.webm', '.mov'].includes(ext)) preview = `<video controls preload="metadata" src="${pfx}/s/${esc(s.token)}/dl?inline=1"></video>`;
      else if (['.mp3', '.wav', '.ogg', '.m4a', '.flac'].includes(ext)) preview = `<audio controls preload="metadata" src="${pfx}/s/${esc(s.token)}/dl?inline=1"></audio>`;
      else if (['.jpg', '.jpeg', '.png', '.gif', '.webp'].includes(ext)) preview = `<img src="${pfx}/s/${esc(s.token)}/dl?inline=1" alt="${esc(s.nome)}">`;

      return this._responderHtml(res, 200, `📄 ${s.nome}`, `
        <div class="badges">${expBadge}<span class="badge">${fmtBytes(infoArqs.bytes)}</span><span class="badge">${esc(restDl)}</span></div>
        ${preview}
        <div><a class="btn" href="${pfx}/s/${esc(s.token)}/dl">⬇ Baixar arquivo (${fmtBytes(infoArqs.bytes)})</a></div>
        ${scriptRelogio}`);
    }

    const linhas = infoArqs.arquivos.map((a, idx) => `
      <div class="item">
        <span title="${esc(a.rel)}">📄 ${esc(a.rel)}</span>
        <div style="display:flex;align-items:center;gap:10px">
          <small>${fmtBytes(a.node.size || 0)}</small>
          <a class="btn sec" style="padding:5px 10px;font-size:12px" href="${pfx}/s/${esc(s.token)}/dl?i=${idx}">Baixar</a>
        </div>
      </div>`).join('');

    return this._responderHtml(res, 200, `📁 ${s.nome}`, `
      <div class="badges">${expBadge}<span class="badge">${infoArqs.arquivos.length} arquivo(s) · ${fmtBytes(infoArqs.bytes)}</span><span class="badge">${esc(restDl)}</span></div>
      <div><a class="btn" href="${pfx}/s/${esc(s.token)}/zip">📦 Baixar pasta inteira (.zip)</a></div>
      <div class="lista">${linhas}</div>
      ${scriptRelogio}`);
  }

  async _servirArquivo(req, res, s, idxParam) {
    const infoArqs = this._coletarArquivos(s.path, s.origem || 'td');
    const idx = infoArqs.isDir ? Math.max(0, Math.min(infoArqs.arquivos.length - 1, parseInt(idxParam, 10) || 0)) : 0;
    const item = infoArqs.arquivos[idx];
    if (!item) { res.writeHead(404); return res.end('Não encontrado'); }
    const node = item.node;
    const size = node.size || 0;
    const nomeArq = baseOf(node.path);

    let start = 0, end = Math.max(0, size - 1), status = 200;
    if (req.headers.range && size > 0) {
      const m = /bytes=(\d*)-(\d*)/.exec(req.headers.range);
      if (m) {
        start = m[1] === '' ? Math.max(size - Number(m[2]), 0) : Number(m[1]);
        if (m[1] !== '' && m[2] !== '') end = Math.min(Number(m[2]), size - 1);
        if (start >= size || start > end) { res.writeHead(416, { 'Content-Range': `bytes */${size}` }); return res.end(); }
        status = 206;
      }
    }

    this._registrarDownload(req, s);

    const ext = path.extname(nomeArq).toLowerCase();
    const inline = req.url.includes('inline=1');
    const disp = `${inline ? 'inline' : 'attachment'}; filename*=UTF-8''${encodeURIComponent(nomeArq)}`;
    const headers = {
      'Content-Type': MIME_MAP[ext] || 'application/octet-stream',
      'Content-Length': size === 0 ? 0 : end - start + 1,
      'Accept-Ranges': 'bytes',
      'Content-Disposition': disp,
    };
    if (status === 206) headers['Content-Range'] = `bytes ${start}-${end}/${size}`;
    res.writeHead(status, headers);
    if (size === 0) return res.end();

    let aborted = false;
    const onStop = () => { aborted = true; };
    res.on('close', onStop);
    res.on('error', onStop);
    req.on('aborted', onStop);
    const writeChunk = async (buf) => {
      if (aborted || res.destroyed || res.writableEnded) { aborted = true; return; }
      let ok = false;
      try { ok = res.write(buf); } catch { aborted = true; return; }
      if (!ok) {
        await new Promise((r) => {
          const fin = () => { res.off('drain', fin); res.off('close', fin); res.off('error', fin); r(); };
          res.once('drain', fin);
          res.once('close', fin);
          res.once('error', fin);
        });
      }
    };
    try {
      for await (const buf of this._lerItem(node, start, end)) {
        if (aborted || res.destroyed) break;
        await writeChunk(buf);
      }
    } finally {
      res.off('close', onStop);
      res.off('error', onStop);
      req.off('aborted', onStop);
    }
    if (!aborted && !res.destroyed && !res.writableEnded) {
      try { res.end(); } catch {}
    }
  }

  /** Gera e transmite um arquivo .zip em tempo real (STORE + Data Descriptor UTF-8) sem usar espaço em disco. */
  async _servirZipPasta(req, res, s) {
    const infoArqs = this._coletarArquivos(s.path, s.origem || 'td');
    this._registrarDownload(req, s);
    const zipName = `${s.nome}.zip`;
    res.writeHead(200, {
      'Content-Type': 'application/zip',
      'Content-Disposition': `attachment; filename*=UTF-8''${encodeURIComponent(zipName)}`,
    });

    let aborted = false;
    const onStop = () => { aborted = true; };
    res.on('close', onStop);
    res.on('error', onStop);
    req.on('aborted', onStop);
    const writeBuf = async (b) => {
      if (aborted || res.destroyed || res.writableEnded) { aborted = true; return; }
      let ok = false;
      try { ok = res.write(b); } catch { aborted = true; return; }
      if (!ok) {
        await new Promise((r) => {
          const fin = () => { res.off('drain', fin); res.off('close', fin); res.off('error', fin); r(); };
          res.once('drain', fin);
          res.once('close', fin);
          res.once('error', fin);
        });
      }
    };

    const central = [];
    let offsetZip = 0;

    try {
      for (const item of infoArqs.arquivos) {
      if (aborted) break;
      const nd = item.node;
      const nameBuf = Buffer.from(item.rel.replace(/\\/g, '/'), 'utf8');
      const localOffset = offsetZip;

      // Local File Header (30 bytes + nome; flags 0x0808 = Data Descriptor + UTF-8; method 0 = STORE)
      const lfh = Buffer.alloc(30);
      lfh.writeUInt32LE(0x04034b50, 0);
      lfh.writeUInt16LE(20, 4);
      lfh.writeUInt16LE(0x0808, 6);
      lfh.writeUInt16LE(0, 8);
      lfh.writeUInt16LE(0, 10);
      lfh.writeUInt16LE(0x5821, 12);
      lfh.writeUInt16LE(nameBuf.length, 26);
      await writeBuf(lfh);
      await writeBuf(nameBuf);
      offsetZip += 30 + nameBuf.length;

      let crc = 0;
      let fWritten = 0;
      if ((nd.size || 0) > 0) {
        for await (const buf of this._lerItem(nd, 0, nd.size - 1)) {
          if (aborted) break;
          crc = crc32Update(crc, buf);
          fWritten += buf.length;
          offsetZip += buf.length;
          await writeBuf(buf);
        }
      }

      // Data Descriptor (16 bytes)
      const dd = Buffer.alloc(16);
      dd.writeUInt32LE(0x08074b50, 0);
      dd.writeUInt32LE(crc >>> 0, 4);
      dd.writeUInt32LE(fWritten >>> 0, 8);
      dd.writeUInt32LE(fWritten >>> 0, 12);
      await writeBuf(dd);
      offsetZip += 16;

      // Central Directory Entry (46 bytes + nome)
      const cde = Buffer.alloc(46);
      cde.writeUInt32LE(0x02014b50, 0);
      cde.writeUInt16LE(20, 4);
      cde.writeUInt16LE(20, 6);
      cde.writeUInt16LE(0x0808, 8);
      cde.writeUInt16LE(0, 10);
      cde.writeUInt16LE(0, 12);
      cde.writeUInt16LE(0x5821, 14);
      cde.writeUInt32LE(crc >>> 0, 16);
      cde.writeUInt32LE(fWritten >>> 0, 20);
      cde.writeUInt32LE(fWritten >>> 0, 24);
      cde.writeUInt16LE(nameBuf.length, 28);
      cde.writeUInt32LE(localOffset >>> 0, 42);
      central.push(cde, nameBuf);
    }

      if (!aborted) {
        const cdOffset = offsetZip;
        let cdSize = 0;
        for (const b of central) { cdSize += b.length; await writeBuf(b); }
        const count = Math.floor(central.length / 2);
        const eocd = Buffer.alloc(22);
        eocd.writeUInt32LE(0x06054b50, 0);
        eocd.writeUInt16LE(count, 8);
        eocd.writeUInt16LE(count, 10);
        eocd.writeUInt32LE(cdSize >>> 0, 12);
        eocd.writeUInt32LE(cdOffset >>> 0, 16);
        await writeBuf(eocd);
        if (!aborted && !res.destroyed && !res.writableEnded) {
          try { res.end(); } catch {}
        }
      }
    } finally {
      res.off('close', onStop);
      res.off('error', onStop);
      req.off('aborted', onStop);
    }
  }
}

module.exports = { GerenciadorPartilha };
