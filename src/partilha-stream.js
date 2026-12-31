'use strict';
// Streaming E2EE em chunks fixos (4/8/16 MB) com AES-256-GCM + SHA-256 por chunk e retomada.
// Formato de chunk em disco: [magic "TDC1" 4B][iv 12B][ciphertext N B][tag GCM 16B]
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const CHUNK_SIZES_MB = [4, 8, 16];
const MAGIC = Buffer.from('TDC1');
const HEADER_LEN = 4 + 12;
const TAG_LEN = 16;

function normalizarChunkMB(v, padrao = 4) {
  const n = Number(v);
  return CHUNK_SIZES_MB.includes(n) ? n : padrao;
}
function chunkBytes(chunkMB) {
  return normalizarChunkMB(chunkMB) * 1024 * 1024;
}
function sha256Hex(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}
function b64u(buf) {
  return Buffer.from(buf).toString('base64url');
}
function deB64u(s) {
  return Buffer.from(String(s || ''), 'base64url');
}
function erroAborto() {
  const e = new Error('Operação cancelada.');
  e.name = 'AbortError';
  e.code = 'ABORT_ERR';
  return e;
}
function conferirSignal(signal) {
  if (signal && signal.aborted) throw erroAborto();
}
function nomeChunk(i) {
  return String(i).padStart(6, '0') + '.tdc';
}
function caminhoChunk(dir, i) {
  return path.join(dir, 'chunks', nomeChunk(i));
}
function nomeSeguro(rel) {
  const partes = String(rel || '').replace(/\\/g, '/').split('/').filter((p) => p && p !== '.' && p !== '..');
  return partes.map((p) => p.replace(/[<>:"|?*\x00-\x1f]/g, '_')).join(path.sep) || 'arquivo';
}

function encriptarMeta(meta, key) {
  const iv = crypto.randomBytes(12);
  const cipher = crypto.createCipheriv('aes-256-gcm', key, iv);
  const ct = Buffer.concat([cipher.update(Buffer.from(JSON.stringify(meta), 'utf8')), cipher.final()]);
  return { iv: b64u(iv), ct: b64u(ct), tag: b64u(cipher.getAuthTag()) };
}
function decriptarMeta(metaEnc, key) {
  if (!metaEnc || !metaEnc.iv || !metaEnc.ct || !metaEnc.tag) throw new Error('Manifesto sem metadados.');
  try {
    const d = crypto.createDecipheriv('aes-256-gcm', key, deB64u(metaEnc.iv));
    d.setAuthTag(deB64u(metaEnc.tag));
    const raw = Buffer.concat([d.update(deB64u(metaEnc.ct)), d.final()]);
    return JSON.parse(raw.toString('utf8'));
  } catch {
    throw new Error('Chave de desencriptação inválida ou metadados corrompidos.');
  }
}
function encriptarChunkBuf(plain, key) {
  const iv = crypto.randomBytes(12);
  const cipher = crypto.createCipheriv('aes-256-gcm', key, iv);
  const ct = Buffer.concat([cipher.update(plain), cipher.final()]);
  const tag = cipher.getAuthTag();
  return { iv, ct, tag, hash: sha256Hex(plain), len: plain.length };
}
function montarArquivoChunk({ iv, ct, tag }) {
  return Buffer.concat([MAGIC, iv, ct, tag]);
}
function decifrarArquivoChunk(buf, key, hashEsperado, lenEsperado) {
  if (!Buffer.isBuffer(buf) || buf.length < HEADER_LEN + TAG_LEN) throw new Error('Chunk truncado.');
  if (!buf.subarray(0, 4).equals(MAGIC)) throw new Error('Chunk com assinatura inválida.');
  const iv = buf.subarray(4, 16);
  const ct = buf.subarray(16, buf.length - TAG_LEN);
  const tag = buf.subarray(buf.length - TAG_LEN);
  let plain;
  try {
    const d = crypto.createDecipheriv('aes-256-gcm', key, iv);
    d.setAuthTag(tag);
    plain = Buffer.concat([d.update(ct), d.final()]);
  } catch {
    throw new Error('Falha de autenticação AEAD no chunk (chave errada ou dados corrompidos).');
  }
  if (typeof lenEsperado === 'number' && plain.length !== lenEsperado) {
    throw new Error('Tamanho de chunk divergente.');
  }
  if (hashEsperado && sha256Hex(plain) !== hashEsperado) {
    throw new Error('Hash SHA-256 do chunk não confere.');
  }
  return plain;
}

async function escreverAtomico(destino, buf) {
  const tmp = destino + '.tmp';
  await fs.promises.writeFile(tmp, buf);
  await fs.promises.rename(tmp, destino);
}

/**
 * Empacota itens em chunks E2EE em disco e grava manifest.json (metadados cifrados com a chave).
 * @param {object} o
 * @param {string} o.dir pasta destino do stream (manifest.json + chunks/)
 * @param {string} o.nome nome da partilha
 * @param {boolean} o.isDir
 * @param {Array<{rel:string,size:number}>} o.itens
 * @param {(item:{rel:string,size:number}) => AsyncIterable<Buffer>} o.abrirItem
 * @param {number} o.chunkMB
 * @param {Buffer} o.key chave AES-256 (32 bytes) — nunca gravada no manifesto
 */
async function empacotarStream({ dir, nome, isDir, itens, abrirItem, chunkMB, key, onProgress, signal }) {
  if (!Buffer.isBuffer(key) || key.length !== 32) throw new Error('Chave E2EE inválida.');
  const mb = normalizarChunkMB(chunkMB);
  const chunkSize = mb * 1024 * 1024;
  const totalBytes = itens.reduce((s, it) => s + (Number(it.size) || 0), 0);
  const chunksDir = path.join(dir, 'chunks');
  await fs.promises.rm(dir, { recursive: true, force: true });
  await fs.promises.mkdir(chunksDir, { recursive: true });

  const hashes = [];
  let acumulados = [];
  let acumuladoLen = 0;
  let done = 0;
  let ultimoEmit = 0;

  const emitir = (forcar = false) => {
    if (!onProgress) return;
    const agora = Date.now();
    if (!forcar && agora - ultimoEmit < 200) return;
    ultimoEmit = agora;
    onProgress({ done, total: totalBytes, etapa: `Encriptando "${nome}" (chunk ${hashes.length + 1})...` });
  };

  const gravarChunk = async () => {
    if (!acumuladoLen) return;
    const plain = acumulados.length === 1 ? acumulados[0] : Buffer.concat(acumulados, acumuladoLen);
    const enc = encriptarChunkBuf(plain, key);
    const idx = hashes.length;
    hashes.push(enc.hash);
    const arquivo = montarArquivoChunk(enc);
    await escreverAtomico(caminhoChunk(dir, idx), arquivo);
    acumulados = [];
    acumuladoLen = 0;
  };

  for (const item of itens) {
    conferirSignal(signal);
    if (!item.size) continue;
    for await (const bloco of abrirItem(item)) {
      conferirSignal(signal);
      let b = Buffer.isBuffer(bloco) ? bloco : Buffer.from(bloco);
      if (!b.length) continue;
      while (b.length) {
        const espaco = chunkSize - acumuladoLen;
        if (b.length >= espaco) {
          acumulados.push(b.subarray(0, espaco));
          acumuladoLen += espaco;
          b = b.subarray(espaco);
          done += espaco;
          await gravarChunk();
          emitir();
        } else {
          acumulados.push(b);
          acumuladoLen += b.length;
          done += b.length;
          b = Buffer.alloc(0);
        }
      }
    }
  }
  await gravarChunk();

  const meta = { nome, isDir, itens: itens.map((it) => ({ rel: it.rel, size: Number(it.size) || 0 })) };
  const manifest = {
    v: 1,
    tipo: 'tdstream',
    alg: 'aes-256-gcm',
    chunkMB: mb,
    chunkSize,
    totalBytes,
    totalChunks: hashes.length,
    meta: encriptarMeta(meta, key),
    hashes,
  };
  await escreverAtomico(path.join(dir, 'manifest.json'), Buffer.from(JSON.stringify(manifest), 'utf8'));
  emitir(true);
  return manifest;
}

function normalizarManifest(manifest) {
  if (!manifest || typeof manifest !== 'object') throw new Error('Manifesto inválido.');
  if (manifest.v !== 1 || manifest.tipo !== 'tdstream') throw new Error('Formato de manifesto não suportado.');
  if (!Array.isArray(manifest.hashes)) throw new Error('Manifesto sem lista de hashes.');
  const totalChunks = Number(manifest.totalChunks);
  if (!Number.isInteger(totalChunks) || totalChunks < 0 || totalChunks !== manifest.hashes.length) {
    throw new Error('Contagem de chunks do manifesto inconsistente.');
  }
  const chunkSize = Number(manifest.chunkSize);
  if (!Number.isFinite(chunkSize) || chunkSize < 1024 * 1024 || chunkSize > 32 * 1024 * 1024) {
    throw new Error('Tamanho de chunk inválido no manifesto.');
  }
  const totalBytes = Number(manifest.totalBytes);
  if (!Number.isFinite(totalBytes) || totalBytes < 0) throw new Error('Tamanho total inválido no manifesto.');
  const esperado = totalChunks === 0 ? 0 : (totalChunks - 1) * chunkSize;
  if (totalChunks === 0 ? totalBytes !== 0 : (totalBytes <= esperado || totalBytes > esperado + chunkSize)) {
    throw new Error('Tamanho total não corresponde à contagem de chunks.');
  }
  return manifest;
}

function tamanhoChunkPlano(manifest, i) {
  const cs = Number(manifest.chunkSize);
  if (i < manifest.totalChunks - 1) return cs;
  if (i >= manifest.totalChunks) return 0;
  return manifest.totalBytes - (manifest.totalChunks - 1) * cs;
}

async function verificarChunkEmDisco(dir, i, key, manifest) {
  try {
    const buf = await fs.promises.readFile(caminhoChunk(dir, i));
    decifrarArquivoChunk(buf, key, manifest.hashes[i], tamanhoChunkPlano(manifest, i));
    return true;
  } catch {
    return false;
  }
}

/**
 * Descriptografa os chunks em disco (todos presentes) para a pasta destino final.
 * Consome um chunk por vez em memória (no máx. chunkSize).
 */
async function extrairStream({ dir, key, manifest, destino, onProgress, signal }) {
  normalizarManifest(manifest);
  const meta = decriptarMeta(manifest.meta, key);
  const itens = (Array.isArray(meta.itens) ? meta.itens : []).map((it) => ({ rel: nomeSeguro(it.rel), size: Number(it.size) || 0 }));
  const soma = itens.reduce((s, it) => s + it.size, 0);
  if (soma !== manifest.totalBytes) throw new Error('Metadados não correspondem ao total de bytes do manifesto.');

  const baseDir = String(destino || '').trim();
  if (!baseDir) throw new Error('Pasta de destino inválida.');
  const destinoBase = meta.isDir ? path.join(baseDir, nomeSeguro(meta.nome)) : baseDir;
  await fs.promises.mkdir(destinoBase, { recursive: true });

  let itemIdx = 0;
  let restanteItem = 0;
  let fh = null;
  const abrirProximo = async () => {
    while (itemIdx < itens.length) {
      const it = itens[itemIdx];
      const outPath = meta.isDir ? path.join(destinoBase, it.rel) : path.join(destinoBase, nomeSeguro(meta.nome));
      await fs.promises.mkdir(path.dirname(outPath), { recursive: true });
      if (it.size === 0) {
        await fs.promises.writeFile(outPath, Buffer.alloc(0));
        itemIdx++;
        continue;
      }
      if (fh) { try { await fh.close(); } catch {} fh = null; }
      fh = await fs.promises.open(outPath, 'w');
      restanteItem = it.size;
      return;
    }
    if (fh) { try { await fh.close(); } catch {} fh = null; }
  };

  let done = 0;
  let ultimoEmit = 0;
  await abrirProximo();
  try {
    for (let i = 0; i < manifest.totalChunks; i++) {
      conferirSignal(signal);
      const buf = await fs.promises.readFile(caminhoChunk(dir, i));
      const plain = decifrarArquivoChunk(buf, key, manifest.hashes[i], tamanhoChunkPlano(manifest, i));
      let off = 0;
      while (off < plain.length) {
        if (!fh) await abrirProximo();
        if (!fh) throw new Error('Chunks excedem o total de bytes dos itens.');
        const n = Math.min(restanteItem, plain.length - off);
        await fh.write(plain, off, n);
        off += n;
        restanteItem -= n;
        done += n;
        if (restanteItem === 0) {
          await fh.close();
          fh = null;
          itemIdx++;
          await abrirProximo();
        }
      }
      if (onProgress) {
        const agora = Date.now();
        if (agora - ultimoEmit > 250 || i === manifest.totalChunks - 1) {
          ultimoEmit = agora;
          onProgress({ done, total: manifest.totalBytes, etapa: `Extraindo "${meta.nome}" (${i + 1}/${manifest.totalChunks})...` });
        }
      }
      // Remove o chunk cifrado já consumido para liberar espaço em disco
      try { await fs.promises.unlink(caminhoChunk(dir, i)); } catch {}
    }
    while (fh) await abrirProximo();
    if (fh) throw new Error('Itens incompletos após extração dos chunks.');
    if (itemIdx < itens.length) throw new Error('Nem todos os itens foram extraídos dos chunks.');
  } finally {
    if (fh) { try { await fh.close(); } catch {} }
  }
  return { destinoBase, totalArquivos: itens.length, bytes: manifest.totalBytes, meta };
}

/** Descobre a chave a partir do fragmento #k=... (nunca enviada a trackers/DHT/relays). */
function extrairChaveDeLink(link) {
  const s = String(link || '');
  const m = s.match(/[#&?]k=([A-Za-z0-9_-]{40,})/);
  if (!m) return null;
  try {
    const buf = Buffer.from(m[1], 'base64url');
    return buf.length === 32 ? buf : null;
  } catch {
    return null;
  }
}
function montarFragmentoChave(key) {
  return `#k=${Buffer.from(key).toString('base64url')}`;
}
function removerFragmento(link) {
  const s = String(link || '');
  const i = s.indexOf('#');
  return i >= 0 ? s.slice(0, i) : s;
}

module.exports = {
  CHUNK_SIZES_MB,
  MAGIC,
  normalizarChunkMB,
  chunkBytes,
  sha256Hex,
  b64u,
  deB64u,
  erroAborto,
  nomeChunk,
  caminhoChunk,
  nomeSeguro,
  encriptarMeta,
  decriptarMeta,
  encriptarChunkBuf,
  montarArquivoChunk,
  decifrarArquivoChunk,
  empacotarStream,
  normalizarManifest,
  tamanhoChunkPlano,
  verificarChunkEmDisco,
  extrairStream,
  extrairChaveDeLink,
  montarFragmentoChave,
  removerFragmento,
};
