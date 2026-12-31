'use strict';
// Cliente I2P mínimo via SAM v3 (bridge local 127.0.0.1:7656): sessão STREAM transient + STREAM FORWARD/ACCEPT.
const net = require('net');
const crypto = require('crypto');

const B32_ALFABETO = 'abcdefghijklmnopqrstuvwxyz234567';
function base32Minusculo(buf) {
  let bits = 0;
  let valor = 0;
  let saida = '';
  for (const byte of buf) {
    valor = (valor << 8) | byte;
    bits += 8;
    while (bits >= 5) {
      saida += B32_ALFABETO[(valor >>> (bits - 5)) & 31];
      bits -= 5;
    }
  }
  if (bits > 0) saida += B32_ALFABETO[(valor << (5 - bits)) & 31];
  return saida;
}
function b32DeDestination(destB64) {
  const raw = Buffer.from(String(destB64 || '').trim(), 'base64');
  return base32Minusculo(crypto.createHash('sha256').update(raw).digest()) + '.b32.i2p';
}
function lerLinhaSocket(socket, timeoutMs = 10000) {
  return new Promise((resolve, reject) => {
    let buf = Buffer.alloc(0);
    let fim = false;
    const limpar = () => {
      clearTimeout(t);
      socket.off('data', onData);
      socket.off('error', onErr);
      socket.off('close', onClose);
    };
    const falhar = (e) => { if (fim) return; fim = true; limpar(); reject(e); };
    const onErr = (e) => falhar(e || new Error('Erro SAM.'));
    const onClose = () => falhar(new Error('Conexão SAM encerrada.'));
    const onData = (chunk) => {
      buf = Buffer.concat([buf, chunk]);
      const i = buf.indexOf(0x0a);
      if (i < 0) {
        if (buf.length > 65536) falhar(new Error('Linha SAM longa demais.'));
        return;
      }
      if (fim) return;
      fim = true;
      limpar();
      const linha = buf.subarray(0, i).toString('utf8').replace(/\r$/, '');
      const resto = buf.subarray(i + 1);
      socket.pause();
      if (resto.length) { try { socket.unshift(resto); } catch {} }
      resolve(linha);
    };
    const t = setTimeout(() => falhar(new Error('Tempo esgotado aguardando resposta do SAM (I2P).')), timeoutMs);
    socket.on('data', onData);
    socket.on('error', onErr);
    socket.on('close', onClose);
    socket.resume();
  });
}
function abrirSocket(host, porta, timeoutMs = 4000) {
  return new Promise((resolve, reject) => {
    const s = net.connect({ host, port: porta });
    let fim = false;
    const t = setTimeout(() => { if (!fim) { fim = true; s.destroy(); reject(new Error('Tempo esgotado ligando ao SAM (I2P).')); } }, timeoutMs);
    s.once('connect', () => { if (!fim) { fim = true; clearTimeout(t); resolve(s); } });
    s.once('error', (e) => { if (!fim) { fim = true; clearTimeout(t); reject(e); } });
  });
}
function parametrosLinha(linha) {
  const out = {};
  const re = /([A-Z0-9_]+)=("[^"]*"|\S+)/g;
  let m;
  while ((m = re.exec(String(linha || '')))) out[m[1]] = m[2].replace(/^"|"$/g, '');
  return out;
}

class ClienteI2P {
  constructor({ host = '127.0.0.1', porta = 7656, log } = {}) {
    this.host = host;
    this.porta = porta;
    this.log = log || (() => {});
    this._parar = false;
    this._ctrl = null;
    this.enderecoB32 = null;
    this._sessaoId = 'tdmrm';
    this._portaLocal = 0;
    this._loopPromise = null;
  }

  async disponivel() {
    try {
      const s = await abrirSocket(this.host, this.porta, 900);
      try { s.write('HELLO VERSION MIN=3.0 MAX=3.3\n'); const l = await lerLinhaSocket(s, 1500); return /RESULT=OK/i.test(l); }
      finally { try { s.destroy(); } catch {} }
    } catch {
      return false;
    }
  }

  async iniciarServico({ portaLocal } = {}) {
    if (!portaLocal) throw new Error('Porta local do servidor HTTP não informada para o I2P.');
    this._portaLocal = portaLocal;
    if (this._ctrl && this.enderecoB32) return this.enderecoB32;
    let s;
    try { s = await abrirSocket(this.host, this.porta, 3000); } catch (e) {
      throw new Error(`SAM do I2P indisponível em ${this.host}:${this.porta} (ative o roteador I2P com SAM habilitado). Detalhe: ${e.message}`);
    }
    this._ctrl = s;
    s.on('error', () => {});
    s.write('HELLO VERSION MIN=3.0 MAX=3.3\n');
    const hello = await lerLinhaSocket(s, 4000);
    if (!/RESULT=OK/i.test(hello)) throw new Error('SAM recusou o HELLO: ' + hello);
    s.write(`SESSION CREATE STYLE=STREAM ID=${this._sessaoId} DESTINATION=TRANSIENT\n`);
    let linha = await lerLinhaSocket(s, 15000);
    if (/^SESSION STATUS/i.test(linha)) linha = await lerLinhaSocket(s, 15000);
    const p = parametrosLinha(linha);
    if (String(p.RESULT || '').toUpperCase() !== 'OK') throw new Error('Falha ao criar sessão I2P: ' + linha);
    if (!p.DESTINATION) throw new Error('SAM não retornou o DESTINATION da sessão I2P (atualize o roteador I2P para SAM 3.3).');
    this.enderecoB32 = b32DeDestination(p.DESTINATION);
    this._parar = false;
    this._loopPromise = this._aceitarLoop().catch((e) => this.log('Loop I2P encerrado:', e.message));
    return this.enderecoB32;
  }

  async _aceitarLoop() {
    while (!this._parar) {
      let s;
      try {
        s = await abrirSocket(this.host, this.porta, 3000);
        s.on('error', () => {});
        s.write(`STREAM ACCEPT ID=${this._sessaoId} SILENT=false\n`);
        const linha = await lerLinhaSocket(s, 60000);
        const p = parametrosLinha(linha);
        if (String(p.RESULT || '').toUpperCase() !== 'OK') { try { s.destroy(); } catch {} continue; }
        this._encaminharParaLocal(s);
      } catch {
        if (s) { try { s.destroy(); } catch {} }
        if (this._parar) break;
        await new Promise((r) => setTimeout(r, 700));
      }
    }
  }

  _encaminharParaLocal(samSocket) {
    const local = net.connect({ host: '127.0.0.1', port: this._portaLocal });
    local.on('error', () => { try { samSocket.destroy(); } catch {} });
    samSocket.on('error', () => { try { local.destroy(); } catch {} });
    samSocket.pipe(local);
    local.pipe(samSocket);
    local.on('close', () => { try { samSocket.destroy(); } catch {} });
    samSocket.on('close', () => { try { local.destroy(); } catch {} });
  }

  /** Abre um socket de dados I2P para um destino .b32.i2p (para requisições HTTP via I2P). */
  async conectar(destino) {
    if (!this._ctrl || !this.enderecoB32) throw new Error('Sessão I2P não iniciada.');
    const s = await abrirSocket(this.host, this.porta, 4000);
    s.on('error', () => {});
    s.write('HELLO VERSION MIN=3.0 MAX=3.3\n');
    const hello = await lerLinhaSocket(s, 4000);
    if (!/RESULT=OK/i.test(hello)) { try { s.destroy(); } catch {} throw new Error('SAM recusou HELLO: ' + hello); }
    s.write(`STREAM CONNECT ID=${this._sessaoId} DESTINATION=${destino} SILENT=false\n`);
    const linha = await lerLinhaSocket(s, 30000);
    const p = parametrosLinha(linha);
    if (String(p.RESULT || '').toUpperCase() !== 'OK') { try { s.destroy(); } catch {} throw new Error('Falha ao conectar via I2P: ' + linha); }
    return s;
  }

  parar() {
    this._parar = true;
    if (this._ctrl) { try { this._ctrl.write(`SESSION REMOVE ID=${this._sessaoId}\n`); } catch {} try { this._ctrl.destroy(); } catch {} this._ctrl = null; }
    this.enderecoB32 = null;
  }
}

module.exports = { ClienteI2P, base32Minusculo, b32DeDestination, parametrosLinha };
