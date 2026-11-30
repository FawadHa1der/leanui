import http from "node:http"; import fs from "node:fs"; import path from "node:path";
const root = process.argv[2], port = +process.argv[3];
const types = { ".html": "text/html", ".js": "text/javascript", ".mjs": "text/javascript", ".wasm": "application/wasm", ".json": "application/json", ".css": "text/css" };
http.createServer((q, r) => {
  let p = path.join(root, decodeURIComponent(new URL(q.url, "http://x").pathname)); if (p.endsWith("/")) p += "index.html";
  fs.readFile(p, (e, b) => { if (e) { r.writeHead(404); r.end("no"); return; } r.writeHead(200, { "content-type": types[path.extname(p)] || "application/octet-stream" }); r.end(b); });
}).listen(port, "127.0.0.1", () => console.log("serving", root, port));
