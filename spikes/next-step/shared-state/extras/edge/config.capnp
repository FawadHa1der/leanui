using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [
    (name = "main", worker = .w),
    (name = "dodisk", disk = (path = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay/edge/do", writable = true)),
    (name = "static", disk = (path = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay/repo/dist/together")),
  ],
  sockets = [ (name = "http", address = "127.0.0.1:5385", http = (), service = "main") ],
);
const w :Workerd.Worker = (
  modules = [ (name = "worker.mjs", esModule = embed "worker.mjs") ],
  compatibilityDate = "2026-10-01",
  durableObjectNamespaces = [ (className = "Room", uniqueKey = "leanui-together-spike") ],
  durableObjectStorage = (localDisk = "dodisk"),
  bindings = [ (name = "ROOM", durableObjectNamespace = "Room"), (name = "STATIC", service = "static") ],
);
