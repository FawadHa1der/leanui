using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [ (name = "main", worker = .w), (name = "dodisk", disk = (path = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/server-edge/room/do", writable = true)) ],
  sockets = [ (name = "http", address = "127.0.0.1:8811", http = (), service = "main") ],
);
const w :Workerd.Worker = (
  modules = [
    (name = "worker.mjs", esModule = embed "worker.mjs"),
    (name = "loader3.mjs", esModule = embed "loader3.mjs"),
    (name = "app.wasm", wasm = embed "app.wasm"),
  ],
  compatibilityDate = "2026-10-01",
  durableObjectNamespaces = [ (className = "Room", uniqueKey = "leanui-room-probe") ],
  durableObjectStorage = (localDisk = "dodisk"),
  bindings = [ (name = "ROOM", durableObjectNamespace = "Room") ],
);
