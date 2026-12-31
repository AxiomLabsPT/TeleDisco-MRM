'use strict';
// Proxy SOCKS5 local opcional (ex.: Cloudflare WARP 127.0.0.1:40000) com Forçar TCP, bloqueio de UDP e kill-switch.
const net = require('net');
const http = require('http');
const https = require('https');

function cfgProxy(config) {
  const c = config || {};
  const host = String(c.socksHost || '127.0.0.1').trim() || '127.0.0.1';
  const porta = parseInt(c.socksPort, 10) || 40000;
  return {
    ativo: !!c.socksAtivo,
    host,
    porta,
    forcarTcp: c.socksForcarTcp !== false,
    killSwitch: c.killSwitch !== false,
  };
}
function ehHostLocal(host) {
  const h = String(host || '').toLowerCase().replace(/^\[|\]$/g, '');
  return h === 'localhost' || h === '127.0.0.1' || h === '::1' || h === '0.0.0.0' || h.endsWith('.localhost');
}
function parseProxyTexto(txt, padraoHost = '127.0.0.1', padraoPorta = 40000) {
  const s = String(txt || '').trim().replace(/^socks5h?:\/\//i, '');
  if (!s) return { host: padraoHost, porta: padraoPorta };
  const m = s.match(/^\[?([^\]]+?)\]?(?::(\d{1,5}))?$/);
  if (!m) return { host: padraoHost, porta: padraoPorta };
  const porta = parseInt(m[2], 10);
  return { host: m[1] || padraoHost, porta: porta > 0 && porta < 65536 ? porta : padraoPorta };
}

class ProxySocks {
  /**
   * @param {() => object} getConfig devolve config atual (socksAtivo, socksHost, socksPort, socksForcarTcp, killSwitch)
   * @param {(...args:any[]) => void} log
   */
  constructor(getConfig, log) {
    this.getConfig = getConfig;
    this.log = log || (() => {});
    this.status = 'desligado'; // desligado | ok | caindo | bloqueado
    this.ultimoErro = '';
    this.ultimaVerificacao = 0;
    this._bloqueios = 0;
  }

  config() {
    return cfgProxy(this.getConfig ? this.getConfig() : {});
  }

  info() {
    const c = this.config();
    return {
      ativo: c.ativo,
      host: c.host,
      porta: c.porta,
      forcarTcp: c.forcarTcp,
      killSwitch: c.killSwitch,
      status: c.ativo ? this.status : 'desligado',
      ultimoErro: this.ultimoErro,
      ultimaVerificacao: this.ultimaVerificacao,
      bloqueios: this._bloqueios,
    };
  }

  _testarTcp(host, porta, timeoutMs = 1500) {
    return new Promise((resolve) => {
      let fim = false;
      const s = net.connect({ host, port: porta });
      const encerrar = (ok, err) => {
        if (fim) return;
        fim = true;
        clearTimeout(t);
        try { s.destroy(); } catch {}
        resolve({ ok, erro: err || '' });
      };
      const t = setTimeout(() => encerrar(false, 'tempo esgotado ao ligar ao proxy SOCKS5'), timeoutMs);
      s.once('connect', () => encerrar(true));
      s.once('error', (e) => encerrar(false, e.message || String(e)));
    });
  }

  async verificar() {
    const c = this.config();
    if (!c.ativo) {
      this.status = 'desligado';
      this.ultimoErro = '';
      return this.info();
    }
    if (!c.host || !c.porta) {
      this.status = 'bloqueado';
      this.ultimoErro = 'Proxy SOCKS5 ativo sem endereço/porta válidos.';
      this._bloqueios++;
      return this.info();
    }
    const r = await this._testarTcp(c.host, c.porta);
    this.ultimaVerificacao = Date.now();
    if (r.ok) {
      this.status = 'ok';
      this.ultimoErro = '';
    } else {
      this.status = c.killSwitch ? 'bloqueado' : 'caindo';
      this.ultimoErro = `Proxy SOCKS5 ${c.host}:${c.porta} indisponível: ${r.erro}`;
      if (c.killSwitch) this._bloqueios++;
      this.log('Proxy SOCKS5:', this.ultimoErro);
    }
    return this.info();
  }

  _erroKill(msg) {
    this.status = 'bloqueado';
    this.ultimoErro = msg;
    this._bloqueios++;
    const e = new Error(msg);
    e.code = 'TDPROXY_KILLSWITCH';
    return e;
  }

  /**
   * Regra de saída antes de qualquer operação de rede nova. Em modo UDP com proxy ativo + Forçar TCP, bloqueia.
   * Se o proxy ativo ainda não foi testado, testa agora (para o kill-switch não depender de clique manual).
   */
  async prepararSaida({ protocolo = '', udp = false } = {}) {
    const c = this.config();
    if (!c.ativo) return { direto: true };
    if (udp && c.forcarTcp) {
      const e = new Error(`Proxy SOCKS5 ativo (Forçar TCP): ${protocolo || 'operação'} usa UDP e foi bloqueada para não vazar seu IP real.`);
      e.code = 'TDPROXY_UDP';
      throw e;
    }
    if (this.status === 'desligado' || this.status === 'ok' || !this.ultimaVerificacao) {
      await this.verificar();
    }
    if (this.status === 'bloqueado' && c.killSwitch) {
      throw this._erroKill(`Kill-switch ativo: proxy SOCKS5 ${c.host}:${c.porta} indisponível. Envio/receção bloqueados para não cair em ligação direta.`);
    }
    if (this.status !== 'ok' && !c.killSwitch) {
      this.log('Proxy SOCKS5 indisponível; kill-switch desligado — seguindo em ligação direta.');
      return { direto: true };
    }
    return { direto: false, proxy: { host: c.host, porta: c.porta } };
  }

  /** Abre socket TCP através do SOCKS5 (ou direto se proxy desligado / kill-switch desligado). Nunca cai direto com kill-switch ligado. */
  connect({ host, port, timeoutMs = 15000, protocolo = '', permitirLocalDireto = true } = {}) {
    const c = this.config();
    if (!c.ativo) return this._connectDireto(host, port, timeoutMs);
    if (permitirLocalDireto && ehHostLocal(host)) return this._connectDireto(host, port, timeoutMs);
    if (this.status === 'desligado') {
      return this.verificar().then(() => this.connect({ host, port, timeoutMs, protocolo, permitirLocalDireto }));
    }
    if (this.status === 'bloqueado' && c.killSwitch) {
      return Promise.reject(this._erroKill(`Kill-switch ativo: proxy SOCKS5 ${c.host}:${c.porta} indisponível (${protocolo || host}).`));
    }
    let SocksClient;
    try { ({ SocksClient } = require('socks')); } catch {
      return Promise.reject(this._erroKill('Módulo socks não instalado; proxy SOCKS5 indisponível (kill-switch bloqueou a ligação direta).'));
    }
    return SocksClient.createConnection({
      proxy: { host: c.host, port: c.porta, type: 5 },
      command: 'connect',
      destination: { host, port },
      timeout: timeoutMs,
    }).then((info) => info.socket).catch((err) => {
      this.status = c.killSwitch ? 'bloqueado' : 'caindo';
      this.ultimoErro = `Falha no proxy SOCKS5 ${c.host}:${c.porta} (${protocolo || host}): ${err.message || err}`;
      this.log(this.ultimoErro);
      if (c.killSwitch) throw this._erroKill(`Kill-switch ativo: ${this.ultimoErro}. Ligação direta bloqueada.`);
      this.log('Kill-switch desligado; usando ligação direta após falha do proxy.');
      return this._connectDireto(host, port, timeoutMs);
    });
  }

  _connectDireto(host, port, timeoutMs) {
    return new Promise((resolve, reject) => {
      const s = net.connect({ host, port });
      let fim = false;
      const t = setTimeout(() => { if (!fim) { fim = true; s.destroy(); reject(new Error('Tempo esgotado ao conectar.')); } }, timeoutMs);
      s.once('connect', () => { if (!fim) { fim = true; clearTimeout(t); resolve(s); } });
      s.once('error', (e) => { if (!fim) { fim = true; clearTimeout(t); reject(e); } });
    });
  }

  /**
   * Requisição HTTP(S) com suporte a proxy SOCKS5, timeout e AbortSignal. Devolve {status, headers, res} (stream).
   */
  request({ url, method = 'GET', headers = {}, body = null, timeoutMs = 60000, signal = null, protocolo = '' } = {}) {
    return new Promise((resolve, reject) => {
      let u;
      try { u = new URL(url); } catch { return reject(new Error('URL inválida: ' + url)); }
      const mod = u.protocol === 'https:' ? https : http;
      const destPort = Number(u.port) || (u.protocol === 'https:' ? 443 : 80);
      const c = this.config();
      const usarProxy = c.ativo && !ehHostLocal(u.hostname);
      const cabecalhos = { Host: u.host, 'User-Agent': 'TeleDisco-MRM/1.3', ...headers };

      if (c.ativo && ehHostLocal(u.hostname)) {
        // Daemon local (Kubo/ZeroNet): nunca sai para a internet; não passa pelo proxy para não quebrar loopback.
        if (c.forcarTcp === false) { /* permitido */ }
      }

      if (usarProxy && this.status === 'bloqueado' && c.killSwitch) {
        return reject(this._erroKill(`Kill-switch ativo: proxy SOCKS5 indisponível (${protocolo || u.hostname}).`));
      }

      let req;
      try {
        req = mod.request({
          protocol: u.protocol,
          hostname: u.hostname,
          port: destPort,
          path: u.pathname + u.search,
          method,
          headers: cabecalhos,
          ...(usarProxy ? {
            agent: false,
            createConnection: (_opts, cb) => {
              this.connect({ host: u.hostname, port: destPort, timeoutMs, protocolo: protocolo || 'http' })
                .then((socket) => cb(null, socket))
                .catch((err) => cb(err));
            },
          } : {}),
        }, (res) => resolve({ status: res.statusCode || 0, headers: res.headers || {}, res, req }));
      } catch (err) {
        return reject(err);
      }

      let abortado = false;
      const falhar = (err) => {
        if (abortado) return;
        abortado = true;
        try { req.destroy(); } catch {}
        reject(err);
      };
      const onAbort = () => {
        const e = new Error('Operação cancelada.');
        e.name = 'AbortError';
        falhar(e);
      };
      if (signal) {
        if (signal.aborted) return onAbort();
        signal.addEventListener('abort', onAbort, { once: true });
      }
      req.setTimeout(timeoutMs, () => falhar(new Error('Tempo esgotado na requisição HTTP.')));
      req.on('error', falhar);
      if (body) req.write(body);
      req.end();
    });
  }
}

module.exports = { ProxySocks, cfgProxy, ehHostLocal, parseProxyTexto };
