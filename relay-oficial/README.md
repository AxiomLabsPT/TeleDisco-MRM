# Relay Oficial do TeleDisco MRM

Este servidor permite que **todos os utilizadores do TeleDisco MRM** gerem links web públicos P2P com **0% de exposição do IP público** e **sem precisarem de configurar nada**.

## Como publicar gratuitamente (ex.: Render / Railway / Fly.io / VPS)
1. Suba esta pasta (`relay-oficial`) ou aponte o serviço Node.js para `npm install && npm start` (porta `process.env.PORT` ou `8787`).
2. Copie o endereço HTTPS gerado (ex.: `https://teledisco-relay.onrender.com`).
3. Cole no TeleDisco MRM em **Partilha → Modo do túnel → Relay Oficial** (ou defina `DEFAULT_RELAY_URL` em `src/partilha.js` antes de compilar para já vir ativado para todos).
