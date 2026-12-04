# Continuous integration and deployment

`.github/workflows/ci.yml` builds and tests everything on every push and pull request. On `main`
(a push, or a manual run of the workflow on `main`), it then deploys the LeanUI site (`examples/Site.lean`) to Cloudflare, served by a native Lean
server in a Cloudflare container.

## The test job

One `ubuntu-24.04` job does all of it in order. Each step depends on the one before it. It starts
once the `iris` job (the verified concurrency kernels, `iris/README.md`: Lean 4.36 and iris-lean,
about 1.5 minutes with its cache) has passed, because the site serves that job's page: the job
uploads `dist/iris` without the native programs and the C sources as the `iris-page` artifact, and
this job downloads it into `dist/iris` before step 6.

1. **Lean**: elan installs the toolchains named by each project: `lean-toolchain` (4.34.0),
   `vir/lean-toolchain` (4.36.0-rc1), and `roster/notary/lean-toolchain` and
   `qed64/lean-toolchain` (both 4.35.0). The installations are cached.
2. **Native**: `lake build` (the `.lake/build` cache makes it incremental; after a `lakefile.toml`
   change it starts from the newest build of the same toolchain), then every test
   executable: `leanui-tests`, `leanui-props`, `leanui-syntax-tests`, `leanui-kit-tests`,
   `leanui-server-tests`, `leanui-todomvc-tests`, `leanui-notes-tests`, `leanui-editor-tests`,
   `leanui-sync-tests`.
3. **wasm64**: `toolchain/image.sh` builds the emsdk image from the fork's
   `docker-wasm64/Dockerfile` at the pinned commit. `toolchain/build-archives.sh` builds the
   single-threaded runtime archives (about half an hour on a hosted runner, then cached until
   `toolchain/fork.lock`, the patch or the script changes). `tests/browser/run-all.sh
   --build-only` builds the apps the browser suites load: the wasm64 builds, then the lean-vir
   builds of the benchmarked apps (`vir/build.sh`, its `vir/.lake` cached like `.lake/build`), the
   QED64 lane (`qed64/build.sh`), the race page (`bench/race/build.sh`, into `dist/race`) and the
   Roster demo's verify page (`roster/verify/build.sh`, with Rust's `wasm32-wasip1` target and
   Lean 4.35). The QED64 lane's downloads and builds are cached in two parts: per lock
   (`qed64/qed64.lock.json` and `qed64/lean-toolchain`), the downloads (about 260 MB: QED64's
   runtime and `Init`, Node 24) and what is made from them alone (Std compiled by `lean.wasm`,
   `lean.wasm`'s `.br` and `.gz`), about 620 MB unpacked; per source, the rest of
   `qed64/tools/bake.sh`'s work (LeanUI and the apps compiled by `lean.wasm`, the snapshot) and
   `qed64/.lake`, about 70 MB. A cold build of the lane takes a few minutes (`qed64/README.md`,
   "Building"); with both caches and no change, seconds. The job sets `LEANUI_QED64=require`, so a
   race without the lane fails.
4. **QED64 under Node**: `qed64/test/node.mjs`, on the Node 24 that `qed64/tools/node.sh` pins
   (`lean.wasm` needs Memory64; the rest of the job runs Node 22): the lane's sessions, booted as
   the page boots them, must send updates byte-identical to the compiled reference's (about 30 s).
5. **Browsers**: Playwright 1.62.1 is installed outside the checkout (`LEANUI_PLAYWRIGHT_FROM`
   points the tests at it; see `tests/browser/playwright.mjs`), then `tests/browser/run-all.sh`
   runs every suite in Chromium and Firefox: todomvc, site, counter, keyed-dom, fuzz, templates,
   apply-semantics, server, effects, bench-smoke, pixels, editor, video, depth, race (with the
   QED64 lane, on a cross-origin isolated server), the Roster demo's (the app against
   `leanui-roster`, which notarizes, and the receipt it makes on the verify page), and the shared
   sheet's (`together`: tabs in separate browser contexts against a `leanui-site` that the test
   starts, restarts once and stops; `docs/SYNC.md`, section 6).
6. **Container**: `deploy/cloudflare/stage.sh` stages the site server and its files (`dist/site`,
   `dist/editor`, `dist/race`, `dist/roster` with the Roster demo's one receipt, notarized then,
   `dist/iris`, what the verified-threads page loads, and `dist/together`, the shared sheet's app),
   and writes brotli (quality 11) and gzip siblings of every `.wasm`, `.js`, `.mjs`, `.irpkg`,
   `.ndjson` and `.json` file. The exception is the QED64 lane's `dist/race/qed64-rt` (`qed64/build.sh`): its
   `apps.<h>.snap.gz` is the snapshot itself, not a sibling, and `lean.wasm` keeps the brotli 9
   siblings it came with (quality 11 would take 4 more minutes for 1.6 MB less).
   The image is built for `linux/amd64` and started, and `/`, the wasm, the stylesheet, the
   editor, the video lab, the race page (with a wasm64 and a lean-vir file of it, and the QED64
   lane's `lean.wasm` and snapshot) and the Roster demo must answer, the wasm, the lane's
   `lean.wasm` (immutable) and the receipt brotli-encoded to a client that accepts it; the Roster
   demo's app and verify page are tested in Chromium against it, and so is the verified-threads
   page (`iris/test/page.mjs`, short runs), after its HTML, its `COOP`/`COEP` headers and a
   brotli-encoded translated module. The shared sheet's page and its wasm must answer, a
   `POST /together/join` must answer three numbers (an id, a secret, an epoch), and a
   `POST /together/sync` made from them must be answered `200`. On `main` the staged files are
   uploaded for the deploy job.

`tests/browser/run-all.sh` is also the local entry point (`--build` builds the apps first). On a
shared machine, run it under the host browser lock.

## The deployment

```
browser ──HTTPS──▶ Worker (deploy/cloudflare/src/worker.js)
                     └─▶ Durable Object "site" ─▶ container: leanui-site --host 0.0.0.0 --port 8080
```

- The **container** runs `leanui-site` (examples/SiteServer.lean, built on the runner) from
  `ubuntu:24.04`, as `nobody`, with no outbound network. It renders every page (SSR), serves the
  wasm build, and runs server-driven sessions for browsers without Memory64 (Safari). It also
  serves the photo editor as its own page, `/editor/` (`dist/editor`, a client-side wasm app with
  no server rendering: browsers without Memory64 get a message instead), its video lab,
  `/editor/video/` (`dist/editor/video`), and the race page, `/race/` (`dist/race`, static files:
  the same apps in vanilla JavaScript, wasm64 and lean-vir side by side, and Lean's interpreter on
  QED64 for a visitor who adds it; `bench/race/`). lean-vir and QED64 run only there: the site and
  the editor are the wasm64 builds. `/race/qed64-rt/`, the QED64 lane's runtime and snapshot, is
  served with year-long `immutable` caching, because its file names change with their content.
  The verified-threads page, `/iris/` (`dist/iris`, static files: plain JavaScript in Web
  Workers next to kernels proved in iris-lean and translated to JavaScript; `iris/README.md`),
  is cross-origin isolated like `/race/`, because its lanes share one `SharedArrayBuffer`.
  And the Roster demo, `/roster/` (`dist/roster`: the app and its verify page, with one receipt
  made when the site was staged; no notary, which needs Lean 4.35; `roster/README.md`).
  And the shared sheet, `/together/` (`dist/together`, a client-side wasm app), whose two
  requests, `POST /together/join` and `POST /together/sync`, this server answers itself.
- **The shared sheet** (`docs/SYNC.md`, section 6) is the one page whose visitors share state
  that lives in the container, and the one page running in wasm that loses something when the
  container stops. Its log is in the memory of the `leanui-site` process: it is gone when the
  container sleeps (see "Sleep") and with every deploy (see "Updates"). A tab of the old log says
  that its sheet is gone, and asks for a reload, when its next request is answered: at its next
  tick while it is asking, and only after its visitor's next input once it has stopped asking,
  as every tab has before the container sleeps. Every open tab sends one request a second
  while its switch is on, whether anything changed or not, at most one more for each thing its
  visitor does, and more only while it reads a log, or sends changes, too long for one request,
  until it has had no input for three minutes (`docs/SYNC.md`, section 4, "No request in a
  loop"). Each request is also a request to the Worker and to the Durable Object. The
  container library renews the sleep timer with every request it forwards (`containerFetch` of
  `@cloudflare/containers` 0.3.7, by reading), so the container stays awake while a tab is
  asking: it can sleep 15 minutes after the last request, which is about 18 minutes after the
  last input in the last open tab.

  What a request costs the server, and how many tabs that ask once a second use up a quarter
  of a core at that cost, is in `docs/SYNC.md`, section 4. It was measured on another machine,
  not in the container and not behind the Worker, and it gives two numbers of tabs: one for a
  server process with four CPUs and a larger one for a process confined to one. How many CPUs
  the container shows the process was not measured. The worst case from the room's limits is
  beyond both: a sheet has up to 1,000 visitors, nothing bounds the tabs that ask at once below
  that, and 1,000 tabs that ask once a second are about twice the larger number and seven to
  ten times the smaller (by section 4's figures as they stand). A tab that stays open asks for
  at least three minutes. The room's requests are answered by the same process, on the same
  quarter of a core, as every page of the site: past what that carries the whole site slows,
  not only the sheet.

  And a reply is not always the one that was measured there, with nothing new in it. It carries
  up to 500 log entries of up to 1,000 bytes each; a full log is up to 10 MB, which every tab
  that opens downloads in 20 requests in a row (`docs/SYNC.md`, section 3); and anyone who has
  joined can write such entries, where the page's own buttons write three bytes at most. A
  reply of 500 entries of 1,000 bytes cost the server 14 to 20 ms of CPU, which was 10 to 39
  times a reply with nothing new (10 to 11 with four CPUs, 26 to 39 with the server on one),
  so one tab that opens on a full log of such entries costs it about 0.3 to 0.4 s (58 rounds
  of 300 requests of each kind over one connection, the ratios from the twelve in which other
  work took less than half a CPU; CI machine, to be re-measured on the reference Mac).

  The Worker needs no change for these requests: it hands every request to the container as it
  is, method and body included (`src/worker.js`: `new Request(request, …)` keeps both, and
  `containerFetch` passes that request on). That was read, not run. What runs is a
  `POST /together/join` after every deploy, the last check of the deploy job's step "Check the
  deployed site (the precompressed wasm, a POST to the shared sheet)": three numbers must come
  back. It shows that a POST reaches the container and that its answer returns, not that a body
  does (a `join` has none), and it uses up one visitor number of the sheet per deploy. Like the
  files before it, it is asked again, up to twenty times, until the answer is right: by
  Cloudflare's documentation a deploy that succeeds has started the rollout, not finished it,
  so the container of the version before may still answer, and on the first deploy with the
  page that one has no such route.
- **Compression**: the server sends the precompressed `.br`/`.gz` siblings to clients that
  accept them (`Content-Encoding`, `Vary: Accept-Encoding`). Brotli at quality 11 is smaller than
  compression on the fly: the site's wasm is 194 KB. The container's response does not reach the
  visitor as is, though: `@cloudflare/containers` (since 0.2.1) pipes every response through an
  `IdentityTransformStream` to count requests in flight, and the Workers runtime decodes the body
  in that pipe and compresses it again on the way out, at brotli quality 5 (the site's wasm became
  236 KB, chunked). `SiteServer.fetch` in `src/worker.js` therefore fetches the container with
  `encodeResponseBody: "manual"`, which keeps its bytes as they are (still chunked, without
  `Content-Length`). Cloudflare also adds br to the request's `Accept-Encoding` before it reaches
  the container, so the server always picks the `.br` sibling, and a client without brotli gets
  the edge's transcode of it. After each deploy the deploy job checks that the served wasm is the
  file the server sent: its size, which the server puts in the ETag, and that it decodes.
- **What the container holds** (`deploy/cloudflare/site`, when the QED64 lane was added):

  | | Size |
  |---|---|
  | `leanui-site`, `dist/site`, `dist/editor`, `dist/roster`, `dist/race` without the lane, with their siblings | 28 MB |
  | `dist/race/qed64-rt/lean.<h>.wasm` | 106.2 MB |
  | its `.br` and `.gz` | 11.0 MB, 16.7 MB |
  | the snapshot, `apps.<h>.snap.gz` | 30.9 MB |
  | `lean.<h>.js`, the Worker, the licences, with siblings | 0.2 MB |

  The lane is 165 MB of the 193 MB, and `site-container.tgz` grows from 11 MB to 86 MB. It is
  there because the race page offers it (the box "Add Lean's interpreter on QED64 (about 42 MB)"),
  and nothing of it is fetched unless a visitor ticks that box. The unpacked `lean.wasm` never
  reaches a visitor (Cloudflare always asks the container for br), but it must be there: the
  server sends a sibling only in place of a file that exists.
  `Static` reads a whole file into memory for each response, so a visitor who adds the lane makes
  the container hold the 11 MB `.br` and the 31 MB snapshot while they are sent: with the image
  run locally, eight such downloads at once took it from 128 MiB to 363 MiB. A returning visitor
  fetches nothing (the files are immutable). Neither the Worker (no edge cache for
  `/race/qed64-rt/`) nor `Static` (no streaming) takes that load off the container yet.
- **One instance** (`max_instances: 1`, one Durable Object name): a server-driven session lives in
  that process's memory, and so does the shared sheet's log, so every request must reach the same
  process. Without the shared sheet, the site's traffic fits
  one `basic` instance (1/4 vCPU, 1 GiB); what the sheet's tabs can add is above, and was not
  measured in the container. The more sessions are live at once, the more memory it
  takes; `docs/SERVER.md` lists the session caps.
- **Sleep**: the container stops after 15 idle minutes (`sleepAfter`), and the next request
  starts it again, which takes a few seconds. Live sessions end with it. A page whose session is
  gone gets `410` and reloads once (`docs/SERVER.md`), and pages running in wasm are not
  affected, except the shared sheet: its log ends with the process too. On `SIGTERM` the server
  closes its sessions, stops accepting connections and exits when the open connections have
  closed, or 2 seconds later, with status 1, if one has not. A request that is in flight then is
  not completed (`docs/SERVER.md`, "Shutdown").
- **Updates**: `wrangler deploy` builds the image locally, uploads the Worker, then pushes the
  image and rolls the container out (stop with `SIGTERM`, start on the new image). A failed image
  build changes nothing; a failed push leaves the new Worker version live on the old image. Right
  after the first deploy, requests can fail for a few minutes until the container is ready.

## Setup (once, by the repository owner)

1. A Cloudflare account on the **Workers Paid** plan (Containers are not on the free plan; the
   $5/month plan includes 25 GiB-hours of memory, 375 vCPU-minutes and 200 GB-hours of disk a
   month, and usage beyond that is billed).
2. An API token: Cloudflare dashboard → My Profile → API Tokens → Create Token → the **Edit
   Cloudflare Workers** template, limited to your account, plus **Account → Containers → Edit**
   (the template does not include it). Without it the deploy fails after "Uploaded leanui-site",
   on the `.../containers/...` API calls, and the site stays unreachable.
3. The account ID, from the dashboard's Workers & Pages overview.
4. Both as repository secrets (Settings → Secrets and variables → Actions), or with the GitHub CLI:

   ```bash
   gh secret set CLOUDFLARE_API_TOKEN --repo FawadHa1der/leanui
   ```

   ```bash
   gh secret set CLOUDFLARE_ACCOUNT_ID --repo FawadHa1der/leanui
   ```

Until both secrets exist, the deploy job prints a notice and skips the deploy. Everything else
still runs. To redeploy without a new commit, run the workflow on `main` by hand (Actions → CI →
Run workflow). After the deploy it fetches the site's, the editor's and the QED64 lane's wasm with
brotli and fails if a body is not the precompressed file the server sent (see "Compression"
above), and it sends a `POST /together/join`, which must answer three numbers (see "The shared
sheet" above). When `wrangler deploy` fails, the job prints wrangler's own log
(`~/.config/.wrangler/logs`). The site appears at `https://leanui-site.<your-subdomain>.workers.dev`. `wrangler.jsonc` sets `workers_dev: true` (that URL) and `preview_urls: false` (no extra
preview URL per uploaded version). A custom domain is a `routes` entry in `deploy/cloudflare/wrangler.jsonc` (or the dashboard's Domains &
Routes).

## Deploying by hand

The image needs a Linux x86-64 `leanui-site`, so deploy from Linux (or let CI do it), with the
wasm64 archives built once (`toolchain/build-archives.sh`, needs Docker):

```bash
lake build leanui-site leanui-roster && tools/build-app.sh SiteApp site && tools/build-app.sh EditorApp editor &&
  tools/build-app.sh VideoApp editor/video && tools/build-app.sh LifeApp life &&
  tools/build-app.sh BenchApp bench && vir/build.sh && qed64/build.sh && bench/race/build.sh &&
  tools/build-app.sh RosterApp roster && roster/verify/build.sh && iris/build.sh --no-native --no-wasm &&
  tools/build-app.sh TogetherApp together && deploy/cloudflare/stage.sh
```

`qed64/build.sh` (the race's optional QED64 lane, `qed64/README.md`) downloads about 260 MB the
first time; without it the race page has no QED64 lane. `iris/build.sh` (the verified-threads
page, `iris/README.md`) needs Lean 4.36, and Lake fetches iris-lean the first time; the page is
not optional: `stage.sh` stops without `dist/iris`.

```bash
cd deploy/cloudflare && npm install && npx wrangler deploy
```

`wrangler deploy` needs Docker running and `CLOUDFLARE_API_TOKEN` / `CLOUDFLARE_ACCOUNT_ID` in the
environment (or `npx wrangler login`). The versions are pinned in `deploy/cloudflare/package.json`
(no lockfile; CI installs it fresh).
