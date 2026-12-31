'use strict';
// Relay oficial do TeleDisco MRM (HTTP -> WebSocket -> PC do remetente).
// Oculta 100% o IP público do remetente: visitantes veem apenas o IP deste Relay/Cloudflare.
const http = require('http');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = Number(process.env.PORT) || 8787;
const hosts = new Map(); // hostId -> { ws, pending: Map<rid, res> }

const server = http.createServer((req, res) => {
  if (req.url === '/' || req.url === '/health') {
    res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
    return res.end('TeleDisco MRM Relay OK');
  }

  const m = String(req.url || '').match(/^\/h\/([A-Za-z0-9_-]{8,64})(\/.*)$/);
  if (!m) {
    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    return res.end('Link de partilha inválido.');
  }
  const [, hostId, subPath] = m;
  const host = hosts.get(hostId);
  if (!host || host.ws.readyState !== WebSocket.OPEN) {
    res.writeHead(502, { 'Content-Type': 'text/plain; charset=utf-8' });
    return res.end('O remetente está offline ou encerrou esta partilha.');
  }

  const rid = Math.random().toString(36).slice(2) + Date.now().toString(36);
  const chunks = [];
  let bodyLen = 0;
  req.on('data', (d) => {
    bodyLen += d.length;
    if (bodyLen <= 65536) chunks.push(d);
  });
  req.on('end', () => {
    if (host.ws.readyState !== WebSocket.OPEN) {
      if (!res.headersSent) res.writeHead(502);
      return res.end('Remetente desconectado.');
    }
    host.pending.set(rid, res);
    res.on('close', () => {
      if (host.pending.has(rid)) {
        host.pending.delete(rid);
        try { host.ws.send(JSON.stringify({ type: 'abort', rid })); } catch {}
      }
    });

    const fwdHeaders = { ...req.headers };
    delete fwdHeaders.host;
    delete fwdHeaders['x-forwarded-for'];
    delete fwdHeaders['x-real-ip'];
    delete fwdHeaders['cf-connecting-ip'];

    try {
      host.ws.send(JSON.stringify({
        type: 'req',
        rid,
        method: req.method,
        url: subPath,
        headers: fwdHeaders,
        bodyB64: chunks.length ? Buffer.concat(chunks).toString('base64') : '',
      }));
    } catch {
      host.pending.delete(rid);
      if (!res.headersSent) res.writeHead(502);
      res.end('Falha ao encaminhar pedido.');
    }
  });
});

const wss = new WebSocketServer({ noServer: true, maxPayload: 4 * 1024 * 1024 });

server.on('upgrade', (req, socket, head) => {
  const u = new URL(req.url, 'http://localhost');
  if (u.pathname !== '/_td_host') {
    socket.destroy();
    return;
  }
  const hostId = String(u.searchParams.get('id') || '').replace(/[^A-Za-z0-9_-]/g, '');
  if (hostId.length < 8) {
    socket.destroy();
    return;
  }
  wss.handleUpgrade(req, socket, head, (ws) => {
    const prev = hosts.get(hostId);
    if (prev && prev.ws !== ws) {
      try { prev.ws.close(); } catch {}
    }
    const entry = { ws, pending: new Map() };
    hosts.set(hostId, entry);

    const pingIv = setInterval(() => {
      if (ws.readyState === WebSocket.OPEN) {
        try { ws.ping(); } catch {}
      }
    }, 25000);

    ws.on('message', (raw, isBinary) => {
      if (isBinary) {
        // Formato binário: [1 byte len(rid)][rid ASCII][payload]
        const buf = Buffer.isBuffer(raw) ? raw : Buffer.from(raw);
        if (buf.length < 2) return;
        const rLen = buf[0];
        if (buf.length < 1 + rLen) return;
        const rid = buf.subarray(1, 1 + rLen).toString('ascii');
        const payload = buf.subarray(1 + rLen);
        const res = entry.pending.get(rid);
        if (res && !res.destroyed && !res.writableEnded) {
          try { res.write(payload); } catch {}
        }
        return;
      }

      let msg;
      try { msg = JSON.parse(raw.toString('utf8')); } catch { return; }
      const res = entry.pending.get(msg.rid);
      if (!res) return;

      if (msg.type === 'head') {
        if (!res.headersSent && !res.destroyed) {
          const hdrs = { ...(msg.headers || {}) };
          // Reescreve Location de redirect (ex: unlock PIN) para manter o prefixo /h/<hostId>
          if (hdrs.Location && String(hdrs.Location).startsWith('/')) {
            hdrs.Location = `/h/${hostId}${hdrs.Location}`;
          }
          if (hdrs['Set-Cookie']) {
            hdrs['Set-Cookie'] = String(hdrs['Set-Cookie']).replace(/Path=\/s\//i, `Path=/h/${hostId}/s/`);
          }
          res.writeHead(msg.status || 200, hdrs);
        }
      } else if (msg.type === 'end') {
        entry.pending.delete(msg.rid);
        if (!res.destroyed && !res.writableEnded) {
          try { res.end(); } catch {}
        }
      }
    });

    ws.on('close', () => {
      clearInterval(pingIv);
      if (hosts.get(hostId)?.ws === ws) hosts.delete(hostId);
      for (const res of entry.pending.values()) {
        if (!res.destroyed && !res.writableEnded) {
          try { res.end(); } catch {}
        }
      }
      entry.pending.clear();
    });
  });
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`TeleDisco MRM Relay ativo na porta ${PORT}`);
});
