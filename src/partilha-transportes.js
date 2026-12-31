'use strict';
// Camada abstrata ShareTransport + transportes descentralizados:
// libp2p (relay-only no Estrito), IPFS (CID via Kubo), DHT/P2P (WebTorrent sem trackers) e ZeroNet (experimental).
const fs = require('fs');
const os = require('os');
const path = require('path');
const net = require('net');
const crypto = require('crypto');
const streamMod = require('./partilha-stream');
const { nomeChunk, caminhoChunk, extrairChaveDeLink, removerFragmento, montarFragmentoChave } = streamMod;
const { travessiaNAT } = require('./partilha-nat');

const PROTOCOLO_LP2P = '/teledisco/partilha/1.0.0';
const TORRENT_TRACKERS = [
  'udp://tracker.opentrackr.org:1337/announce',
  'udp://open.stealth.si:80/announce',
  'udp://tracker.torrent.eu.org:451/announce',
  'udp://exodus.desync.com:6969/announce',
  'wss://tracker.openwebtorrent.com',
];

const PROTOCOLOS_INFO = [
  { id: 'web', nome: 'Link Web / Cloudflare', descricao: 'Link HTTPS público que abre em qualquer navegador (Cloudflare Quick/Token, Tor, IPv6, LocalTunnel ou rede local).' },
  { id: 'tor', nome: 'Tor (.onion)', descricao: 'Modo Cebola v3 com tor.exe embutido: oculta 100% do IP (mais lento).' },
  { id: 'tdshare', nome: 'Passe (.tdshare)', descricao: 'Passe criptografado na nuvem do Telegram; funciona com o PC desligado.' },
  { id: 'torrent', nome: 'Torrent / Magnet', descricao: 'Seeding direto via WebTorrent com trackers (expõe IP).' },
  { id: 'libp2p', nome: 'libp2p', descricao: 'Framework P2P modular (Noise + Yamux). No Estrito usa apenas Circuit Relay v2 (relay-only).' },
  { id: 'ipfs', nome: 'IPFS (CID)', descricao: 'Endereçamento por conteúdo em chunks E2EE via nó Kubo local (IPFS expõe IP se usado direto).' },
  { id: 'dht', nome: 'DHT / P2P', descricao: 'Descoberta distribuída via DHT do BitTorrent, sem tracker (expõe IP; bloqueado no Estrito).' },
  { id: 'zeronet', nome: 'ZeroNet (Experimental)', descricao: 'Distribuição em site ZeroNet local (experimental; expõe IP e depende de seeders ativos).' },
];

class ShareTransport {
  constructor(id) {
    this.id = id;
    const info = PROTOCOLOS_INFO.find((p) => p.id === id) || { nome: id, descricao: '' };
    this.nome = info.nome;
    this.descricao = info.descricao;
  }
  exposesIp(_ctx) { return true; }
  async publish(_ctx) { throw new Error(`Transporte ${this.id} não implementa publish.`); }
  async fetch(_ctx) { throw new Error(`Transporte ${this.id} não implementa fetch.`); }
  async pause(_ctx) {}
  async resume(_ctx) {}
  async cancel(_ctx) {}
  status(_ctx) { return 'ocioso'; }
}

function relayConfigurado(config) {
  return String((config && config.libp2pRelay) || '').trim().length > 0;
}
function proxyAtivo(config) {
  return !!(config && config.socksAtivo);
}
function proxyForcaTcp(config) {
  return !!(config && config.socksAtivo && config.socksForcarTcp !== false);
}

/** Indica se o protocolo oculta o IP público perante os pares/swarm no contexto atual. */
function protocoloExpoeIP(protocolo, ctx = {}) {
  const config = ctx.config || {};
  const privacidade = ctx.privacidade === 'direto' ? 'direto' : 'estrito';
  const tunnelModo = ctx.tunnelModo || config.tunnelModo || 'auto';
  switch (protocolo) {
    case 'web':
      return !['auto', 'cf_quic', 'cf_http2', 'cf_token', 'tor', 'i2p', 'local'].includes(tunnelModo);
    case 'tor':
    case 'i2p':
    case 'tdshare':
      return false;
    case 'torrent':
    case 'dht':
      return true;
    case 'zeronet':
      return true;
    case 'ipfs':
      // O tráfego de swarm é do daemon Kubo; só há ocultação declarada se o nó estiver atrás de Tor/I2P/VPN/proxy.
      return config.ipfsAtravesProxy !== true;
    case 'libp2p':
      return !(relayConfigurado(config) && (privacidade === 'estrito' || config.libp2pRelayOnly === true || proxyAtivo(config)));
    default:
      return true;
  }
}

/** Valida o protocolo contra o modo de privacidade; lança erro claro quando o modo não é permitido. */
function validarPrivacidade({ protocolo, privacidade = 'estrito', config = {}, tunnelModo = null } = {}) {
  const modo = privacidade === 'direto' ? 'direto' : 'estrito';
  const cfg = config || {};
  const cfgCtx = { ...cfg, ...(tunnelModo ? { tunnelModo } : {}) };
  const ocultaIp = !protocoloExpoeIP(protocolo, { config: cfgCtx, privacidade: modo, tunnelModo: tunnelModo || cfg.tunnelModo });
  if (modo === 'estrito') {
    if (protocolo === 'torrent' || protocolo === 'dht') {
      throw new Error(`Modo Estrito (Ocultar IP) não permite ${protocolo === 'torrent' ? 'Torrent' : 'DHT/P2P'} direto: esses protocolos expõem seu IP público. Mude para o modo Direto (Mais rápido — expõe IP) ou escolha Tor/libp2p relay/IPFS via proxy.`);
    }
    if (protocolo === 'zeronet') {
      throw new Error('Modo Estrito (Ocultar IP) não permite ZeroNet: o cliente ZeroNet local expõe seu IP diretamente. Use o modo Direto ou outro protocolo.');
    }
    if (protocolo === 'ipfs' && cfg.ipfsAtravesProxy !== true) {
      throw new Error('Modo Estrito (Ocultar IP) não permite IPFS com o nó Kubo exposto: o swarm do Kubo revela seu IP. Configure o Kubo atrás de Tor/I2P/VPN/proxy e marque a confirmação em Configurações → Novos protocolos, ou use o modo Direto.');
    }
    if (protocolo === 'libp2p' && !relayConfigurado(cfg)) {
      throw new Error('Modo Estrito (Ocultar IP) no libp2p exige um Circuit Relay v2 configurado (Configurações → Novos protocolos → Relay multiaddr). Sem relay não há como ocultar o IP.');
    }
    if (protocolo === 'libp2p' && proxyAtivo(cfg)) {
      throw new Error('Proxy SOCKS5 ativo: o transporte TCP do libp2p não passa pelo SOCKS5 e vazaria seu IP ao ligar ao relay. Desative o proxy ou use Tor/I2P para publicar.');
    }
    if (protocolo === 'web' && ['ipv6', 'localtunnel'].includes(tunnelModo || cfg.tunnelModo || 'auto')) {
      throw new Error(`Modo Estrito (Ocultar IP) não permite o túnel "${tunnelModo || cfg.tunnelModo}" porque expõe seu IP. Escolha Automático Seguro/Cloudflare/Tor/I2P/Rede Local ou mude para o modo Direto.`);
    }
  } else {
    if (proxyAtivo(cfg)) {
      // Nenhum destes clientes usa o SOCKS5 local: qualquer saída direta vazaria o IP real (viola o kill-switch).
      if (protocolo === 'torrent' || protocolo === 'dht') {
        throw new Error('Proxy SOCKS5 ativo: Torrent/DHT (WebTorrent) usam UDP/TCP diretos e não passam pelo SOCKS5. Desative o proxy ou use Tor/I2P.');
      }
      if (protocolo === 'libp2p') {
        throw new Error('Proxy SOCKS5 ativo: o transporte TCP do libp2p não passa pelo SOCKS5. Desative o proxy ou use Tor/I2P.');
      }
      if (protocolo === 'zeronet') {
        throw new Error('Proxy SOCKS5 ativo: o cliente ZeroNet conecta diretamente aos peers e não passa pelo SOCKS5. Desative o proxy ou use Tor/I2P.');
      }
      if (protocolo === 'ipfs' && cfg.ipfsAtravesProxy !== true) {
        throw new Error('Proxy SOCKS5 ativo: confirme em Configurações → Novos protocolos que o seu nó Kubo (IPFS) já sai por Tor/I2P/VPN/proxy, ou desative o proxy.');
      }
    }
  }
  return {
    privacidade: modo,
    ocultaIp,
    exposicao: ocultaIp ? 'Oculta IP' : 'Expõe IP',
    aviso: ocultaIp ? '' : avisoExposicao(protocolo),
  };
}

function avisoExposicao(protocolo) {
  switch (protocolo) {
    case 'torrent':
    case 'dht':
      return 'Este protocolo expõe seu IP público aos peers/swarm. Use apenas com pessoas de confiança ou ative um túnel.';
    case 'ipfs':
      return 'IPFS expõe o IP do nó Kubo no swarm. Configure o Kubo atrás de Tor/I2P/VPN ou ative o proxy SOCKS5.';
    case 'zeronet':
      return 'ZeroNet conecta diretamente aos peers e expõe seu IP. Não há anonimato real.';
    case 'libp2p':
      return 'libp2p direto anuncia e conecta em endereços IP públicos. Para ocultar, use relay-only (p2p-circuit) no modo Estrito.';
    case 'web':
      return 'Túneis IPv6 Direto/LocalTunnel podem expor seu IP público. Prefira Cloudflare/Tor no modo Estrito.';
    default:
      return 'Este modo pode expor seu IP público.';
  }
}

// ==================== Links ====================
function criarLink(protocolo, descriptor, key) {
  const frag = key ? montarFragmentoChave(key) : '';
  if (protocolo === 'libp2p') {
    return 'tdlp2p:' + Buffer.from(JSON.stringify(descriptor), 'utf8').toString('base64url') + frag;
  }
  if (protocolo === 'ipfs') {
    return 'tdipfs:' + descriptor.cid + frag;
  }
  if (protocolo === 'dht') {
    return 'magnet:?xt=urn:btih:' + descriptor.infoHash + '&dn=' + encodeURIComponent(descriptor.dn || `${descriptor.shareId || 'partilha'}.tdstream`) + frag;
  }
  if (protocolo === 'zeronet') {
    return `tdzero:${descriptor.site}/${descriptor.shareId}` + frag;
  }
  throw new Error('Protocolo sem formato de link: ' + protocolo);
}

function analisarLink(link) {
  const raw = String(link || '').trim();
  if (!raw) return { protocolo: 'desconhecido', key: null, descriptor: null };
  const key = extrairChaveDeLink(raw);
  const semFrag = removerFragmento(raw);
  if (/^TDSHARE1:/i.test(semFrag)) return { protocolo: 'tdshare', key: null, descriptor: { codigo: raw } };
  if (/^tdlp2p:/i.test(semFrag)) {
    let descriptor = null;
    try { descriptor = JSON.parse(Buffer.from(semFrag.slice('tdlp2p:'.length), 'base64url').toString('utf8')); } catch {}
    return { protocolo: 'libp2p', key, descriptor };
  }
  if (/^tdipfs:/i.test(semFrag)) {
    return { protocolo: 'ipfs', key, descriptor: { cid: semFrag.slice('tdipfs:'.length).trim() } };
  }
  if (/^tdzero:/i.test(semFrag)) {
    const resto = semFrag.slice('tdzero:'.length);
    const i = resto.lastIndexOf('/');
    if (i > 0) return { protocolo: 'zeronet', key, descriptor: { site: resto.slice(0, i), shareId: resto.slice(i + 1) } };
    return { protocolo: 'zeronet', key, descriptor: null };
  }
  if (/^magnet:/i.test(semFrag)) {
    const temTracker = /[?&](tr|ws)=/i.test(semFrag);
    const stream = /\.tdstream/i.test(semFrag) || !!key;
    return {
      protocolo: (stream && !temTracker) ? 'dht' : 'torrent',
      key,
      stream,
      descriptor: { magnet: raw, stream: stream && temTracker },
    };
  }
  if (/\.torrent$/i.test(semFrag.replace(/^file:\/\//i, '')) && fs.existsSync(semFrag.replace(/^file:\/\//i, ''))) {
    return { protocolo: 'torrent', key: null, stream: false, descriptor: { arquivo: semFrag.replace(/^file:\/\//i, '') } };
  }
  if (/^https?:\/\//i.test(semFrag)) {
    let host = '';
    try { host = new URL(semFrag).hostname.toLowerCase(); } catch {}
    if (host.endsWith('.onion')) return { protocolo: 'tor', key, descriptor: { url: raw } };
    if (host.endsWith('.i2p')) return { protocolo: 'i2p', key, descriptor: { url: raw } };
    return { protocolo: 'desconhecido', key, descriptor: null };
  }
  if (/^(Qm[1-9A-HJ-NP-Za-km-z]{44}|bafy[a-z2-7]{20,})$/i.test(semFrag)) {
    return { protocolo: 'ipfs', key, descriptor: { cid: semFrag } };
  }
  return { protocolo: 'desconhecido', key, descriptor: null };
}

function avaliarLink(link, config = {}) {
  const a = analisarLink(link);
  if (a.protocolo === 'desconhecido') return { ok: false, protocolo: 'desconhecido', erro: 'Link não reconhecido. Formatos aceitos: TDSHARE1:, magnet:/tddht (magnet sem tracker), .onion, .i2p, tdlp2p:, tdipfs:/CID, tdzero: ou arquivo .torrent.' };
  const cfg = config || {};
  const privacidade = cfg.privacidadePadrao === 'direto' ? 'direto' : 'estrito';
  const expõeIp = protocoloExpoeIP(a.protocolo, { config: cfg, privacidade, tunnelModo: cfg.tunnelModo });
  return {
    ok: true,
    protocolo: a.protocolo,
    stream: !!a.stream,
    chavePresente: !!a.key,
    expõeIp,
    privacidade: expõeIp ? 'expõe IP' : 'oculta IP',
    aviso: expõeIp ? avisoExposicao(a.protocolo) : '',
  };
}

// ==================== Leitura de stream libp2p ====================
class LeitorStream {
  constructor(stream) {
    this.stream = stream;
    this.it = stream[Symbol.asyncIterator]();
    this.buf = Buffer.alloc(0);
    this.fim = false;
  }
  async _encher() {
    if (this.fim) return false;
    const { value, done } = await this.it.next();
    if (done) { this.fim = true; return false; }
    let b;
    if (Buffer.isBuffer(value)) b = value;
    else if (value && typeof value.subarray === 'function') b = Buffer.from(value.subarray());
    else b = Buffer.from(value);
    this.buf = this.buf.length ? Buffer.concat([this.buf, b]) : b;
    return true;
  }
  async lerLinha(max = 4 * 1024 * 1024) {
    for (;;) {
      const i = this.buf.indexOf(0x0a);
      if (i >= 0) {
        const l = this.buf.subarray(0, i).toString('utf8').replace(/\r$/, '');
        this.buf = this.buf.subarray(i + 1);
        return l;
      }
      if (this.buf.length > max) throw new Error('Linha de protocolo grande demais.');
      if (!(await this._encher())) throw new Error('Stream encerrado antes da resposta.');
    }
  }
  async lerExatos(n) {
    const partes = [];
    let got = 0;
    while (got < n) {
      if (this.buf.length) {
        const take = Math.min(this.buf.length, n - got);
        partes.push(this.buf.subarray(0, take));
        this.buf = this.buf.subarray(take);
        got += take;
      } else if (!(await this._encher())) {
        throw new Error('Stream encerrado antes do fim dos dados.');
      }
    }
    return partes.length === 1 ? partes[0] : Buffer.concat(partes, n);
  }
}
function bufferDeMensagem(msg) {
  if (Buffer.isBuffer(msg)) return msg;
  if (msg && typeof msg.subarray === 'function') return Buffer.from(msg.subarray());
  return Buffer.from(msg);
}
async function enviarBufStream(stream, buf) {
  const ok = stream.send(buf);
  if (ok === false) {
    await new Promise((resolve) => {
      const fin = () => { try { stream.off('drain', fin); } catch {} resolve(); };
      try { stream.once('drain', fin); } catch { resolve(); }
    });
  }
}
async function enviarLinhaStream(stream, texto) {
  await enviarBufStream(stream, Buffer.from(String(texto) + '\n', 'utf8'));
}
async function lerLinhaSimplesStream(stream, max = 1024 * 64) {
  const partes = [];
  let total = 0;
  for await (const msg of stream) {
    const b = bufferDeMensagem(msg);
    const i = b.indexOf(0x0a);
    if (i >= 0) {
      partes.push(b.subarray(0, i));
      const linha = Buffer.concat(partes).toString('utf8').replace(/\r$/, '');
      const resto = b.subarray(i + 1);
      if (resto.length) { try { stream.unshift ? stream.unshift(resto) : null; } catch {} }
      return linha;
    }
    partes.push(b);
    total += b.length;
    if (total > max) throw new Error('Linha de requisição grande demais.');
  }
  throw new Error('Stream encerrado sem linha de requisição.');
}
function erroAborto() {
  const e = new Error('Operação cancelada.');
  e.name = 'AbortError';
  e.code = 'ABORT_ERR';
  return e;
}

// ==================== Contexto compartilhado dos transportes ====================
class GerenciadorTransportes {
  constructor({ configRef, proxy, log, onState, dataDir } = {}) {
    this.configRef = configRef || (() => ({}));
    this.proxy = proxy;
    this.log = log || (() => {});
    this.onState = onState || (() => {});
    this.dataDir = dataDir || '';
    this._lpMods = null;
    this._nodosPub = new Map(); // 'relay' | 'direto' -> node
    this._promesasPub = new Map();
    this._nodoCli = null;
    this._sharesLp2p = new Map(); // shareId -> { dir, manifest, pausado }
    this._handlerLp2p = false;
    this._wtDht = null;
    this._dhtSeeds = new Map(); // shareId -> torrent
    this._ultimoErroLp2p = '';
    this._chavePrivada = null;
    this._nat = { modo: null, logs: [], quando: 0 };
    this._relayDisponivel = null;
  }

  natInfo() {
    return { modo: this._nat.modo, logs: this._nat.logs.slice(-40), quando: this._nat.quando };
  }
  get config() { return this.configRef() || {}; }

  info() {
    const nodos = [...this._nodosPub.values()];
    const principal = nodos[0] || null;
    return {
      libp2p: {
        ativo: nodos.length > 0,
        peerId: principal ? principal.peerId.toString() : null,
        enderecos: nodos.flatMap((n) => n.getMultiaddrs().map((a) => a.toString())),
        modos: [...this._nodosPub.keys()],
        shares: [...this._sharesLp2p.keys()],
        ultimoErro: this._ultimoErroLp2p,
      },
      dht: {
        ativo: !!this._wtDht,
        seeds: [...this._dhtSeeds.keys()],
      },
      protocolos: PROTOCOLOS_INFO,
    };
  }

  async _modsLibp2p() {
    if (this._lpMods) return this._lpMods;
    this._lpMods = (async () => {
      const [lp, tcpM, noiseM, yamuxM, identifyM, pingM, relayM, maM, autonatM, dcutrM, bootM, keysM] = await Promise.all([
        import('libp2p'),
        import('@libp2p/tcp'),
        import('@chainsafe/libp2p-noise'),
        import('@chainsafe/libp2p-yamux'),
        import('@libp2p/identify'),
        import('@libp2p/ping'),
        import('@libp2p/circuit-relay-v2'),
        import('@multiformats/multiaddr'),
        import('@libp2p/autonat'),
        import('@libp2p/dcutr'),
        import('@libp2p/bootstrap'),
        import('@libp2p/crypto/keys'),
      ]);
      return {
        createLibp2p: lp.createLibp2p,
        tcp: tcpM.tcp,
        noise: noiseM.noise,
        yamux: yamuxM.yamux,
        identify: identifyM.identify,
        ping: pingM.ping,
        circuitRelayTransport: relayM.circuitRelayTransport,
        multiaddr: maM.multiaddr,
        autonat: autonatM.autonat,
        dcutr: dcutrM.dcutr,
        bootstrap: bootM.bootstrap,
        generateKeyPairFromSeed: keysM.generateKeyPairFromSeed,
      };
    })();
    try { return await this._lpMods; } catch (e) {
      this._lpMods = null;
      throw new Error('Dependências do libp2p não instaladas/carregadas: ' + (e.message || e));
    }
  }

  async _chaveNode(m) {
    if (this._chavePrivada) return this._chavePrivada;
    let seed = null;
    const seedFile = this.dataDir ? path.join(this.dataDir, 'libp2p-seed.hex') : '';
    if (seedFile) {
      try {
        const s = fs.readFileSync(seedFile, 'utf8').trim();
        if (/^[0-9a-f]{64}$/i.test(s)) seed = Buffer.from(s, 'hex');
      } catch {}
    }
    if (!seed) {
      seed = crypto.randomBytes(32);
      if (seedFile) {
        try { fs.mkdirSync(path.dirname(seedFile), { recursive: true }); fs.writeFileSync(seedFile, seed.toString('hex'), 'utf8'); } catch {}
      }
    }
    this._chavePrivada = await m.generateKeyPairFromSeed('Ed25519', new Uint8Array(seed));
    return this._chavePrivada;
  }

  _relayAddr() { return String(this.config.libp2pRelay || '').trim(); }
  /** Normaliza o endereço do relay para escuta: exige /p2p-circuit para reservar circuito. */
  _relayListenAddr() {
    const a = this._relayAddr();
    if (!a) return '';
    if (a.includes('/p2p-circuit')) return a;
    return a.replace(/\/+$/, '') + '/p2p-circuit';
  }
  _bootstrapAddrs() {
    return String(this.config.libp2pBootstrap || '').split(/[\s,;]+/).map((s) => s.trim()).filter((s) => s.startsWith('/'));
  }

  async _criarNodo({ relayOnly = false, cliente = false, porta = 0, chave = null } = {}) {
    const m = await this._modsLibp2p();
    const relayAddr = this._relayListenAddr();
    const boot = this._bootstrapAddrs();
    const privateKey = chave || await this._chaveNode(m);
    const services = { identify: m.identify(), ping: m.ping() };
    // AutoNAT + DCUtR (hole punching) SÓ no modo Direto; no Estrito ficam desligados.
    if (!relayOnly && !cliente) {
      services.autonat = m.autonat();
      services.dcutr = m.dcutr();
    }
    if (!cliente && boot.length) services.bootstrap = m.bootstrap({ list: boot });
    let listen = [];
    if (!cliente) {
      if (relayOnly) {
        if (!relayAddr) throw new Error('Modo Estrito/relay-only exige um Circuit Relay v2 configurado (Configurações → Novos protocolos).');
        listen = [relayAddr];
      } else {
        listen = [porta ? `/ip4/0.0.0.0/tcp/${porta}` : '/ip4/0.0.0.0/tcp/0'];
        if (relayAddr) listen.push(relayAddr);
      }
    }
    const node = await m.createLibp2p({
      privateKey,
      addresses: { listen, announce: [] },
      transports: [m.tcp(), m.circuitRelayTransport()],
      connectionEncrypters: [m.noise()],
      streamMuxers: [m.yamux()],
      services,
    });
    return { node, mods: m };
  }

  async _garantirNodoPublicador({ relayOnly, porta = 0 } = {}) {
    const slot = relayOnly ? 'relay' : 'direto';
    const existente = this._nodosPub.get(slot);
    if (existente) return existente;
    if (this._promesasPub.has(slot)) return this._promesasPub.get(slot);
    const p = (async () => {
      try {
        const { node } = await this._criarNodo({ relayOnly, porta });
        if (!this._handlerLp2p) {
          this._handlerLp2p = true;
          await node.handle(PROTOCOLO_LP2P, (stream) => this._tratarStreamLp2p(stream));
        }
        this._nodosPub.set(slot, node);
        this.log(`Nodo libp2p ativo: ${node.peerId.toString()} (${relayOnly ? 'relay-only' : 'direto'})`);
        this.onState();
        return node;
      } catch (e) {
        this._ultimoErroLp2p = e.message || String(e);
        throw e;
      } finally {
        this._promesasPub.delete(slot);
      }
    })();
    this._promesasPub.set(slot, p);
    return p;
  }

  /** Escolhe uma porta TCP livre em 0.0.0.0 para mapear no NAT (só modo Direto). */
  _portaLivre() {
    return new Promise((resolve) => {
      const srv = net.createServer();
      srv.once('error', () => resolve(0));
      srv.listen(0, '0.0.0.0', () => {
        const p = srv.address().port;
        srv.close(() => resolve(p));
      });
    });
  }

  async _executarNatDireto(portaInterna) {
    try {
      const r = await travessiaNAT({
        modo: 'direto',
        config: this.config,
        portaInterna,
        protocolo: 'TCP',
        log: (m) => this.log(m),
      });
      this._nat = { modo: r.modo, logs: r.logs, quando: Date.now(), resultado: r };
      this.onState();
      return r;
    } catch (e) {
      this._nat = { modo: 'direto', logs: [{ etapa: 'nat', ok: false, detalhe: e.message || String(e), ms: 0, quando: Date.now() }], quando: Date.now() };
      return null;
    }
  }

  async _tratarStreamLp2p(stream) {
    try {
      const linha = await lerLinhaSimplesStream(stream, 65536);
      let req;
      try { req = JSON.parse(linha); } catch { await enviarLinhaStream(stream, JSON.stringify({ ok: false, erro: 'JSON inválido' })); await stream.close(); return; }
      const share = this._sharesLp2p.get(req.shareId);
      if (!share) {
        await enviarLinhaStream(stream, JSON.stringify({ ok: false, erro: 'Partilha não encontrada neste peer.' }));
        await stream.close();
        return;
      }
      if (req.op === 'manifest') {
        await enviarLinhaStream(stream, JSON.stringify({ ok: true, manifest: share.manifest }));
        await stream.close();
        return;
      }
      if (req.op === 'chunk') {
        const i = Number(req.i);
        if (!Number.isInteger(i) || i < 0 || i >= share.manifest.totalChunks) {
          await enviarLinhaStream(stream, JSON.stringify({ ok: false, erro: 'Índice de chunk inválido.' }));
          await stream.close();
          return;
        }
        const caminho = caminhoChunk(share.dir, i);
        const st = await fs.promises.stat(caminho);
        await enviarLinhaStream(stream, JSON.stringify({ ok: true, size: st.size }));
        const rs = fs.createReadStream(caminho, { highWaterMark: 256 * 1024 });
        try {
          for await (const parte of rs) await enviarBufStream(stream, parte);
        } finally {
          rs.destroy();
        }
        await stream.close();
        return;
      }
      await enviarLinhaStream(stream, JSON.stringify({ ok: false, erro: 'Operação desconhecida.' }));
      await stream.close();
    } catch (e) {
      try { stream.abort(e instanceof Error ? e : new Error(String(e))); } catch {}
    }
  }

  async _garantirNodoCliente() {
    if (this._nodoCli) return this._nodoCli;
    const m = await this._modsLibp2p();
    // Chave efémera: não colide com o peerId do publicador quando ambos rodam no mesmo PC.
    const chaveEf = await m.generateKeyPairFromSeed('Ed25519', new Uint8Array(crypto.randomBytes(32)));
    const { node } = await this._criarNodo({ cliente: true, relayOnly: true, chave: chaveEf });
    this._nodoCli = node;
    this._lpMods = m;
    return node;
  }

  async _ipPublico() {
    try {
      const r = await this.proxy.request({ url: 'https://api.ipify.org', timeoutMs: 3500, protocolo: 'NAT' });
      const txt = (await this._lerResposta(r.res, 1024)).toString('utf8').trim();
      if (/^\d{1,3}(\.\d{1,3}){3}$/.test(txt)) return txt;
    } catch {}
    return null;
  }

  async _dialLp2p(descriptor, signal) {
    const node = await this._garantirNodoCliente();
    const m = this._lpMods || await this._modsLibp2p();
    const addrs = Array.isArray(descriptor && descriptor.addrs) ? descriptor.addrs : [];
    if (!addrs.length) throw new Error('Link libp2p sem endereços.');
    let ultimoErro = null;
    for (const a of addrs) {
      if (signal && signal.aborted) throw erroAborto();
      try {
        const stream = await node.dialProtocol(m.multiaddr(a), PROTOCOLO_LP2P, { signal });
        return stream;
      } catch (e) {
        ultimoErro = e;
      }
    }
    throw new Error('Não foi possível conectar ao peer libp2p (' + ((ultimoErro && ultimoErro.message) || 'sem resposta') + '). Verifique se o remetente está online e se o relay está acessível.');
  }

  async _abrirLp2p(descriptor) {
    const base = descriptor;
    const fetcher = {
      abrirStream: async (req, signal) => {
        const stream = await this._dialLp2p(base, signal);
        const onAbort = () => { try { stream.abort(erroAborto()); } catch {} };
        if (signal) {
          if (signal.aborted) { try { stream.abort(erroAborto()); } catch {} throw erroAborto(); }
          signal.addEventListener('abort', onAbort, { once: true });
        }
        try {
          await enviarLinhaStream(stream, JSON.stringify({ ...req, shareId: base.shareId }));
        } catch (e) {
          if (signal) signal.removeEventListener('abort', onAbort);
          throw e;
        }
        return { stream, limpar: () => { if (signal) signal.removeEventListener('abort', onAbort); } };
      },
      async manifest(signal) {
        const { stream, limpar } = await fetcher.abrirStream({ op: 'manifest' }, signal);
        try {
          const leitor = new LeitorStream(stream);
          const linha = await leitor.lerLinha();
          const r = JSON.parse(linha);
          if (!r.ok) throw new Error(r.erro || 'Peer libp2p recusou o manifesto.');
          return r.manifest;
        } finally { limpar(); try { await stream.close(); } catch {} }
      },
      async chunk(i, signal) {
        const { stream, limpar } = await fetcher.abrirStream({ op: 'chunk', i }, signal);
        try {
          const leitor = new LeitorStream(stream);
          const linha = await leitor.lerLinha();
          const r = JSON.parse(linha);
          if (!r.ok) throw new Error(r.erro || 'Peer libp2p recusou o chunk.');
          const buf = await leitor.lerExatos(Number(r.size));
          return buf;
        } finally { limpar(); try { await stream.close(); } catch {} }
      },
    };
    const manifest = await fetcher.manifest();
    return { manifest, fetchChunk: (i, signal) => fetcher.chunk(i, signal), fechar: async () => {} };
  }

  // ---------- IPFS (Kubo HTTP API) ----------
  _ipfsApi() {
    return String(this.config.ipfsApi || 'http://127.0.0.1:5001').trim().replace(/\/+$/, '');
  }
  async _lerResposta(resp, maxBytes = 256 * 1024 * 1024) {
    const cs = [];
    let total = 0;
    for await (const c of resp) {
      total += c.length;
      if (total > maxBytes) throw new Error('Resposta grande demais.');
      cs.push(c);
    }
    return Buffer.concat(cs, total);
  }
  async _ipfsAdd(buf, nome, signal) {
    const api = this._ipfsApi();
    const boundary = '----tdmrm' + crypto.randomBytes(8).toString('hex');
    const head = Buffer.from(`--${boundary}\r\nContent-Disposition: form-data; name="file"; filename="${String(nome).replace(/"/g, '_')}"\r\nContent-Type: application/octet-stream\r\n\r\n`, 'utf8');
    const tail = Buffer.from(`\r\n--${boundary}--\r\n`, 'utf8');
    const body = Buffer.concat([head, buf, tail]);
    const r = await this.proxy.request({
      url: `${api}/api/v0/add?pin=true&cid-version=1&quieter=false`,
      method: 'POST',
      headers: { 'Content-Type': `multipart/form-data; boundary=${boundary}`, 'Content-Length': body.length },
      body,
      timeoutMs: 120000,
      signal,
      protocolo: 'IPFS',
    });
    const txt = (await this._lerResposta(r.res)).toString('utf8');
    if (r.status >= 400) throw new Error(`Kubo (IPFS) recusou o arquivo (${r.status}): ${txt.slice(0, 300)}. Verifique se o nó Kubo está ativo em ${api}.`);
    const linhas = txt.trim().split(/\r?\n/).filter(Boolean).map((l) => { try { return JSON.parse(l); } catch { return null; } }).filter(Boolean);
    const ultimo = linhas[linhas.length - 1];
    if (!ultimo || !ultimo.Hash) throw new Error('Resposta inesperada do Kubo (IPFS).');
    return ultimo.Hash;
  }
  async _ipfsCat(cid, signal, maxBytes = 64 * 1024 * 1024) {
    const api = this._ipfsApi();
    const r = await this.proxy.request({
      url: `${api}/api/v0/cat?arg=${encodeURIComponent(cid)}`,
      method: 'POST',
      headers: { 'Content-Length': 0 },
      timeoutMs: 120000,
      signal,
      protocolo: 'IPFS',
    });
    if (r.status >= 400) {
      const txt = (await this._lerResposta(r.res, 512 * 1024)).toString('utf8');
      throw new Error(`Kubo (IPFS) não encontrou/entregou ${cid} (${r.status}): ${txt.slice(0, 200)}`);
    }
    return this._lerResposta(r.res, maxBytes);
  }
  async _abrirIpfs(descriptor, signal) {
    const idxBuf = await this._ipfsCat(descriptor.cid, signal, 4 * 1024 * 1024);
    let idx;
    try { idx = JSON.parse(idxBuf.toString('utf8')); } catch { throw new Error('Índice IPFS corrompido.'); }
    if (!idx || idx.tipo !== 'tdipfs-index' || !idx.manifest || !Array.isArray(idx.cids)) throw new Error('Índice IPFS inválido.');
    return {
      manifest: idx.manifest,
      fetchChunk: async (i, sinal) => {
        if (!Number.isInteger(i) || i < 0 || i >= idx.cids.length) throw new Error('Chunk IPFS inexistente.');
        return this._ipfsCat(idx.cids[i], sinal, 64 * 1024 * 1024);
      },
      fechar: async () => {},
    };
  }

  // ---------- DHT / P2P (WebTorrent sem trackers) ----------
  clienteDht() {
    if (this._wtDht) return this._wtDht;
    const WebTorrent = require('webtorrent');
    const c = new WebTorrent({ dht: true, lsd: false, webSeeds: false });
    c.on('error', (e) => this.log('Erro DHT/P2P (WebTorrent):', e && e.message ? e.message : e));
    this._wtDht = c;
    return c;
  }
  publicarDht({ shareId, streamDir, key }) {
    return new Promise((resolve, reject) => {
      let client;
      try { client = this.clienteDht(); } catch (e) { return reject(new Error('WebTorrent/DHT indisponível: ' + e.message)); }
      const timer = setTimeout(() => reject(new Error('Tempo esgotado ao semear torrent DHT.')), 60000);
      try {
        client.seed(streamDir, { name: `${shareId}.tdstream`, announce: [] }, (torrent) => {
          clearTimeout(timer);
          this._dhtSeeds.set(shareId, torrent);
          torrent.on('error', (e) => this.log(`Erro DHT "${shareId}":`, e.message));
          const magnetSemTracker = String(torrent.magnetURI || '').replace(/&(tr|ws)=[^&]*/g, '');
          const dn = encodeURIComponent(`${shareId}.tdstream`);
          const descriptor = { infoHash: torrent.infoHash, dn: `${shareId}.tdstream`, shareId };
          const link = `magnet:?xt=urn:btih:${torrent.infoHash}&dn=${dn}${key ? montarFragmentoChave(key) : ''}`;
          resolve({ link, descriptor, magnetSemTracker, torrent });
        });
      } catch (e) {
        clearTimeout(timer);
        reject(e);
      }
    });
  }
  pararDht(shareId) {
    const t = this._dhtSeeds.get(shareId);
    if (t) {
      this._dhtSeeds.delete(shareId);
      try { t.destroy(); } catch {}
    }
    this.onState();
  }

  _procuraArquivo(dir, nome, prof = 0) {
    if (prof > 8) return null;
    let itens = [];
    try { itens = fs.readdirSync(dir, { withFileTypes: true }); } catch { return null; }
    for (const it of itens) {
      const full = path.join(dir, it.name);
      if (it.isFile() && it.name === nome) return full;
    }
    for (const it of itens) {
      if (!it.isDirectory()) continue;
      const r = this._procuraArquivo(path.join(dir, it.name), nome, prof + 1);
      if (r) return r;
    }
    return null;
  }

  // ---------- DHT / P2P e Torrent (WebTorrent) — recepção de stream E2EE ----------
  async _destruirTorrent(torrent) {
    if (!torrent) return;
    await new Promise((resolve) => {
      let fim = false;
      const done = () => { if (!fim) { fim = true; resolve(); } };
      const t = setTimeout(done, 2500);
      try {
        torrent.destroy(() => { clearTimeout(t); done(); });
      } catch { clearTimeout(t); done(); }
    });
  }

  async _abrirWebTorrentStream({ descriptor, stream, signal, onProgress, workDir }) {
    const magnet = removerFragmento(String((descriptor && descriptor.magnet) || ''));
    if (!/^magnet:/i.test(magnet)) throw new Error(stream ? 'Link Torrent sem magnet válido.' : 'Link DHT sem magnet válido.');
    const client = this.clienteDht();
    const base = workDir || path.join(this.dataDir || os.tmpdir(), stream ? 'torrent-recebido' : 'dht-recebido');
    fs.mkdirSync(base, { recursive: true });
    const torrent = client.add(magnet, stream ? { path: base } : { path: base, announce: [] });
    try {
      await new Promise((resolve, reject) => {
        let fim = false;
        const encerrar = (err) => {
          if (fim) return;
          fim = true;
          clearTimeout(t);
          if (signal && onAbort) signal.removeEventListener('abort', onAbort);
          if (err) reject(err); else resolve();
        };
        const onAbort = () => encerrar(erroAborto());
        const t = setTimeout(() => encerrar(new Error(stream
          ? 'Tempo esgotado: nenhum peer Torrent encontrado para esta partilha (trackers/peers offline).'
          : 'Tempo esgotado: nenhum peer DHT encontrado para esta partilha (peers offline ou conteúdo sem seeders).')), 15 * 60 * 1000);
        if (signal) {
          if (signal.aborted) return encerrar(erroAborto());
          signal.addEventListener('abort', onAbort, { once: true });
        }
        torrent.on('error', (e) => encerrar(e instanceof Error ? e : new Error(String(e))));
        torrent.on('warning', (e) => this.log(stream ? 'Aviso Torrent:' : 'Aviso DHT:', e && e.message ? e.message : e));
        torrent.on('download', () => {
          if (onProgress) {
            onProgress({
              done: torrent.downloaded || 0,
              total: torrent.length || 0,
              etapa: `${stream ? 'Baixando Torrent E2EE' : 'Baixando DHT/P2P'}: ${torrent.name || descriptor.dn || '...'} (${torrent.numPeers || 0} peer(s))`,
            });
          }
        });
        torrent.on('done', () => encerrar(null));
      });
      const manifestPath = this._procuraArquivo(base, 'manifest.json');
      if (!manifestPath) throw new Error('Download concluído, mas manifest.json não foi encontrado no torrent.');
      const raiz = path.dirname(manifestPath);
      let manifest;
      try { manifest = JSON.parse(await fs.promises.readFile(manifestPath, 'utf8')); } catch { throw new Error('Manifesto do torrent corrompido.'); }
      return {
        manifest,
        chunksDir: raiz,
        fetchChunk: async (i, sinal) => {
          if (sinal && sinal.aborted) throw erroAborto();
          const p = path.join(raiz, 'chunks', nomeChunk(i));
          if (!p.startsWith(raiz)) throw new Error('Caminho de chunk inválido.');
          return fs.promises.readFile(p);
        },
        fechar: async () => { await this._destruirTorrent(torrent); },
      };
    } catch (e) {
      await this._destruirTorrent(torrent);
      throw e;
    }
  }

  async _abrirDht(descriptor, signal, onProgress, workDir) {
    return this._abrirWebTorrentStream({ descriptor, stream: false, signal, onProgress, workDir });
  }
  async _abrirTorrentStream(descriptor, signal, onProgress, workDir) {
    return this._abrirWebTorrentStream({ descriptor, stream: true, signal, onProgress, workDir });
  }

  /** Semeia um stream E2EE no Torrent (trackers) — o magnet leva a chave só no fragmento #k=. */
  publicarTorrentStream({ shareId, streamDir, key }) {
    return new Promise((resolve, reject) => {
      let client;
      try { client = this.clienteDht(); } catch (e) { return reject(new Error('WebTorrent indisponível: ' + e.message)); }
      const timer = setTimeout(() => reject(new Error('Tempo esgotado ao semear torrent.')), 60000);
      try {
        client.seed(streamDir, { name: `${shareId}.tdstream`, announce: TORRENT_TRACKERS }, (torrent) => {
          clearTimeout(timer);
          this._dhtSeeds.set(shareId, torrent);
          torrent.on('error', (e) => this.log(`Erro torrent "${shareId}":`, e.message));
          const baseMagnet = removerFragmento(String(torrent.magnetURI || ''));
          const link = baseMagnet + (key ? montarFragmentoChave(key) : '');
          const descriptor = { infoHash: torrent.infoHash, dn: `${shareId}.tdstream`, shareId, magnet: baseMagnet };
          resolve({ link, descriptor, magnetSemFrag: baseMagnet, torrent });
        });
      } catch (e) {
        clearTimeout(timer);
        reject(e);
      }
    });
  }

  pararPublicacao(protocolo, shareId) {
    if (protocolo === 'libp2p') {
      this._sharesLp2p.delete(shareId);
      this.onState();
      return;
    }
    if (protocolo === 'dht' || protocolo === 'torrent') {
      this.pararDht(shareId);
      return;
    }
  }

  /** Reativa o seeding de uma partilha persistida após reiniciar o app. */
  async republicarStream({ protocolo, shareId, streamDir, manifest, descriptor, privacidade }) {
    if (!streamDir || !fs.existsSync(path.join(streamDir, 'manifest.json'))) return false;
    if (protocolo === 'libp2p') {
      let man = manifest;
      if (!man) { try { man = JSON.parse(await fs.promises.readFile(path.join(streamDir, 'manifest.json'), 'utf8')); } catch { return false; } }
      this._sharesLp2p.set(shareId, { dir: streamDir, manifest: man });
      const relayOnly = privacidade !== 'direto' || !!this.config.libp2pRelayOnly || proxyAtivo(this.config);
      try { await this._garantirNodoPublicador({ relayOnly }); } catch (e) { this._ultimoErroLp2p = e.message || String(e); this.log('Falha ao reativar nó libp2p:', this._ultimoErroLp2p); }
      this.onState();
      return true;
    }
    if (protocolo === 'dht') {
      try { await this.publicarDht({ shareId, streamDir, key: null }); return true; } catch (e) { this.log('Falha ao reativar seed DHT:', e.message); return false; }
    }
    if (protocolo === 'torrent') {
      try { await this.publicarTorrentStream({ shareId, streamDir, key: null }); return true; } catch (e) { this.log('Falha ao reativar seed Torrent:', e.message); return false; }
    }
    return false;
  }

  // ---------- ZeroNet (experimental, UiServer local) ----------
  _zeronetBase() {
    return String(this.config.zeronetUrl || 'http://127.0.0.1:43110').trim().replace(/\/+$/, '');
  }
  async _zeronetWrapperKey(signal) {
    const cfg = String(this.config.zeronetWrapperKey || '').trim();
    try {
      const r = await this.proxy.request({ url: this._zeronetBase() + '/', timeoutMs: 5000, signal, protocolo: 'ZeroNet' });
      const txt = (await this._lerResposta(r.res, 512 * 1024)).toString('utf8');
      const m = txt.match(/wrapper_key\s*=\s*["']([A-Za-z0-9_-]+)["']/);
      if (m) return m[1];
    } catch {}
    return cfg || '';
  }
  async _zeronetCliente(signal) {
    const key = await this._zeronetWrapperKey(signal);
    if (!key) throw new Error(`ZeroNet local não encontrado em ${this._zeronetBase()} (ative o ZeroNet com UiServer ou informe a wrapper_key em Configurações → Novos protocolos).`);
    let WebSocket;
    try { WebSocket = require('ws'); } catch { throw new Error('Dependência ws não instalada para ZeroNet.'); }
    const wsUrl = this._zeronetBase().replace(/^http/i, 'ws') + `/ZeroNet-Internal/Websocket?wrapper_key=${encodeURIComponent(key)}`;
    const ws = new WebSocket(wsUrl);
    await new Promise((resolve, reject) => {
      const t = setTimeout(() => reject(new Error('Tempo esgotado conectando ao WebSocket do ZeroNet.')), 6000);
      ws.once('open', () => { clearTimeout(t); resolve(); });
      ws.once('error', (e) => { clearTimeout(t); reject(new Error('WebSocket ZeroNet: ' + (e.message || e))); });
    });
    let seq = 1;
    const pend = new Map();
    ws.on('message', (data) => {
      let msg;
      try { msg = JSON.parse(data.toString('utf8')); } catch { return; }
      if (msg.cmd === 'response' && pend.has(msg.to)) {
        const p = pend.get(msg.to);
        pend.delete(msg.to);
        clearTimeout(p.t);
        p.resolve(msg.result);
      }
    });
    ws.on('close', () => {
      for (const p of pend.values()) { clearTimeout(p.t); p.reject(new Error('Conexão WebSocket ZeroNet encerrada.')); }
      pend.clear();
    });
    const cmd = (nome, params = [], timeoutMs = 30000) => new Promise((resolve, reject) => {
      const id = seq++;
      const t = setTimeout(() => { pend.delete(id); reject(new Error(`ZeroNet não respondeu ao comando ${nome}.`)); }, timeoutMs);
      pend.set(id, { resolve, reject, t });
      try { ws.send(JSON.stringify({ cmd: nome, params, id })); }
      catch (e) { clearTimeout(t); pend.delete(id); reject(e); }
    });
    return { ws, cmd, fechar: () => { try { ws.close(); } catch {} } };
  }
  _zeronetSiteConfig() {
    return String(this.config.zeronetSite || '').trim();
  }
  async _abrirZeronet(descriptor, signal) {
    const base = this._zeronetBase();
    const site = String(descriptor.site || '').replace(/[^A-Za-z0-9.]/g, '');
    const shareId = String(descriptor.shareId || '').replace(/[^A-Za-z0-9_-]/g, '');
    if (!site || !shareId) throw new Error('Link ZeroNet inválido.');
    const prefix = `${base}/${site}/teledisco/${shareId}`;
    const baixar = async (url, maxBytes) => {
      const r = await this.proxy.request({ url, timeoutMs: 60000, signal, protocolo: 'ZeroNet' });
      const buf = await this._lerResposta(r.res, maxBytes);
      if (r.status >= 400) throw new Error(`ZeroNet retornou HTTP ${r.status} para ${url}`);
      return buf;
    };
    const mBuf = await baixar(`${prefix}/manifest.json`, 4 * 1024 * 1024);
    let manifest;
    try { manifest = JSON.parse(mBuf.toString('utf8')); } catch { throw new Error('Manifesto ZeroNet corrompido.'); }
    return {
      manifest,
      fetchChunk: (i, sinal) => baixar(`${prefix}/chunks/${nomeChunk(i)}`, 64 * 1024 * 1024),
      fechar: async () => {},
    };
  }

  // ==================== Adapters ShareTransport concretos ====================
  _contexto({ privacidade, tunnelModo }) {
    const config = this.config;
    return { config, privacidade, tunnelModo: tunnelModo || config.tunnelModo || 'auto' };
  }

  /**
   * Publica um stream E2EE já empacotado em disco no transporte escolhido.
   * @returns {{link:string, descriptor:object, exposicao:object, parar:Function}}
   */
  async publicarStream({ protocolo, shareId, nome, streamDir, manifest, key, privacidade = 'estrito', tunnelModo = null }) {
    const ctx = { config: this.config, privacidade, tunnelModo: tunnelModo || this.config.tunnelModo || 'auto' };
    const regra = validarPrivacidade({ protocolo, privacidade, config: this.config, tunnelModo: tunnelModo || this.config.tunnelModo });
    let descriptor;
    let link;
    let parar = async () => {};

    if (protocolo === 'libp2p') {
      const relayOnly = privacidade === 'estrito' || !!this.config.libp2pRelayOnly || proxyAtivo(this.config);
      await this.proxy.prepararSaida({ protocolo: 'libp2p', udp: false });
      let porta = 0;
      let natRes = null;
      if (!relayOnly) {
        porta = await this._portaLivre();
        if (privacidade === 'direto') natRes = await this._executarNatDireto(porta);
      }
      const node = await this._garantirNodoPublicador({ relayOnly, porta });
      this._sharesLp2p.set(shareId, { dir: streamDir, manifest });
      const peerId = node.peerId.toString();
      const norm = (a) => (a.endsWith('/p2p/' + peerId) ? a : `${a}/p2p/${peerId}`);
      let addrs = node.getMultiaddrs().map((a) => a.toString());
      if (relayOnly) {
        addrs = addrs.filter((a) => a.includes('/p2p-circuit'));
        const relayManual = this._relayListenAddr();
        if (relayManual) addrs.unshift(`${relayManual}/p2p/${peerId}`);
      } else {
        addrs = addrs.filter((a) => !a.includes('/p2p-circuit'));
        if (privacidade === 'direto' && natRes && porta) {
          const pub = await this._ipPublico();
          if (pub) addrs.unshift(`/ip4/${pub}/tcp/${porta}`);
        }
      }
      addrs = [...new Set(addrs.map(norm))];
      if (!addrs.length) {
        this._sharesLp2p.delete(shareId);
        throw new Error(relayOnly
          ? 'libp2p em modo relay-only sem endereço /p2p-circuit ativo. Confira o Relay multiaddr configurado em Configurações → Novos protocolos.'
          : 'Nodo libp2p sem endereços de escuta disponíveis.');
      }
      descriptor = { v: 1, protocolo: 'libp2p', shareId, peerId, addrs };
      link = criarLink('libp2p', descriptor, key);
      parar = async () => { this._sharesLp2p.delete(shareId); };
    } else if (protocolo === 'ipfs') {
      await this.proxy.prepararSaida({ protocolo: 'IPFS', udp: false });
      const cids = [];
      const manifestBuf = Buffer.from(JSON.stringify(manifest), 'utf8');
      for (let i = 0; i < manifest.totalChunks; i++) {
        const buf = await fs.promises.readFile(caminhoChunk(streamDir, i));
        const cid = await this._ipfsAdd(buf, nomeChunk(i));
        cids.push(cid);
      }
      const manifestPath = path.join(streamDir, 'manifest.json');
      const cidManifest = await this._ipfsAdd(manifestBuf, 'manifest.json');
      const idx = { v: 1, tipo: 'tdipfs-index', shareId, manifest, cidManifest, cids };
      const cidRoot = await this._ipfsAdd(Buffer.from(JSON.stringify(idx), 'utf8'), `${shareId}.tdipfs.json`);
      descriptor = { cid: cidRoot, shareId };
      link = criarLink('ipfs', descriptor, key);
    } else if (protocolo === 'torrent') {
      await this.proxy.prepararSaida({ protocolo: 'Torrent', udp: true });
      const r = await this.publicarTorrentStream({ shareId, streamDir, key });
      descriptor = r.descriptor;
      link = r.link;
      parar = async () => { this.pararPublicacao('torrent', shareId); };
    } else if (protocolo === 'dht') {
      await this.proxy.prepararSaida({ protocolo: 'DHT/P2P', udp: true });
      const r = await this.publicarDht({ shareId, streamDir, key });
      descriptor = r.descriptor;
      link = r.link;
      parar = async () => { this.pararDht(shareId); };
    } else if (protocolo === 'zeronet') {
      await this.proxy.prepararSaida({ protocolo: 'ZeroNet', udp: false });
      const site = this._zeronetSiteConfig();
      if (!site) throw new Error('Configure o endereço do seu site ZeroNet (ex.: 1Abc...xyz) em Configurações → Novos protocolos → ZeroNet.');
      const cli = await this._zeronetCliente();
      try {
        const escrever = async (inner, buf) => {
          const res = await cli.cmd('fileWrite', [`teledisco/${shareId}/${inner}`, buf.toString('base64')]);
          if (res !== 'ok') throw new Error(`ZeroNet fileWrite falhou (${inner}): ${typeof res === 'string' ? res : JSON.stringify(res)}`);
        };
        await escrever('manifest.json', Buffer.from(JSON.stringify(manifest), 'utf8'));
        for (let i = 0; i < manifest.totalChunks; i++) {
          await escrever(`chunks/${nomeChunk(i)}`, await fs.promises.readFile(caminhoChunk(streamDir, i)));
        }
        const signRes = await cli.cmd('siteSign', [site]);
        if (signRes !== 'ok' && !(signRes && signRes.ok)) {
          throw new Error(`ZeroNet siteSign falhou: ${typeof signRes === 'string' ? signRes : JSON.stringify(signRes)}. O site precisa da chave privada no ZeroNet local.`);
        }
        const pubRes = await cli.cmd('sitePublish', [site]);
        if (pubRes !== 'ok' && !(pubRes && pubRes.ok)) {
          throw new Error(`ZeroNet sitePublish falhou: ${typeof pubRes === 'string' ? pubRes : JSON.stringify(pubRes)}`);
        }
      } finally {
        cli.fechar();
      }
      descriptor = { site, shareId };
      link = criarLink('zeronet', descriptor, key);
    } else {
      throw new Error('Transporte de stream desconhecido: ' + protocolo);
    }

    return {
      link,
      descriptor,
      exposicao: { ...regra, aviso: regra.aviso },
      parar,
    };
  }

  async abrirFonte({ protocolo, descriptor, signal, onProgress, workDir }) {
    if (protocolo === 'libp2p') return this._abrirLp2p(descriptor || {});
    if (protocolo === 'ipfs') return this._abrirIpfs(descriptor || {}, signal);
    if (protocolo === 'zeronet') return this._abrirZeronet(descriptor || {}, signal);
    if (protocolo === 'dht') return this._abrirDht(descriptor || {}, signal, onProgress, workDir);
    if (protocolo === 'torrent' && descriptor && descriptor.stream) return this._abrirTorrentStream(descriptor, signal, onProgress, workDir);
    throw new Error('Transporte sem fonte de stream: ' + protocolo);
  }

  status() {
    return this.info();
  }

  async shutdown() {
    this._sharesLp2p.clear();
    for (const id of [...this._dhtSeeds.keys()]) this.pararDht(id);
    if (this._nodoCli) { try { await this._nodoCli.stop(); } catch {} this._nodoCli = null; }
    for (const [k, n] of [...this._nodosPub.entries()]) {
      try { await n.stop(); } catch {}
      this._nodosPub.delete(k);
    }
    if (this._wtDht) {
      await new Promise((r) => { try { this._wtDht.destroy(() => r()); } catch { r(); } });
      this._wtDht = null;
    }
  }
}

module.exports = {
  PROTOCOLO_LP2P,
  PROTOCOLOS_INFO,
  ShareTransport,
  GerenciadorTransportes,
  protocoloExpoeIP,
  validarPrivacidade,
  avisoExposicao,
  criarLink,
  analisarLink,
  avaliarLink,
  LeitorStream,
  relayConfigurado,
};
