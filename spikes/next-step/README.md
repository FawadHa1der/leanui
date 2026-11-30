# Spike snapshot: the next step for the Lean web pipeline

Saved 2026-11-30 so the work survives the machine it was done on. **Scratch code, not for merging as
it is.** Nothing here is built by `lake build` or by CI, and nothing here is on `main`.

Four ideas were each given a spike of two to three hours on a copy of `main` at `0ccccae` (Lean
4.34.0 unless a folder says otherwise). The smaller probes that led to them are in `probes/`.

## What is in each folder

| Folder | The idea | What is here |
|---|---|---|
| `shared-state/` | Visitors share one state: one writer orders messages into a log, every tab replays it and keeps its own unconfirmed changes on top. | `LeanUI/Sync.lean`, the wrapper `LeanUI/Sync/App.lean`, the proofs, a sample app (`examples/Together*.lean`), a native server, a simulation; a 47-line Durable Object sequencer, the three-tab browser test and the load scripts under `extras/`; logs under `results/`. `report-step/` holds the later proofs about the real program under any network behaviour (`compose/AnyNetwork.lean`, `compose/Program.lean`), a measurement under a CPU quota, and re-runs. |
| `screen-theorems/` | A semantics of a view (nodes, attributes, listeners) and theorems about what the Roster and TodoMVC views show in every reachable state. | `LeanUI/Proofs/Screen.lean`, `LeanUI/Proofs/Lazy.lean`, the statements for the examples, a differential test of the semantics, and the mutation and layout-edit scripts with their results under `extras/`. |
| `ssr-front-door/` | Theorems about the functions between a request and the HTML (escaping, boot JSON, the path gate, a tokenizer round trip), and a check on tag and attribute names. | Eight proof modules under `LeanUI/Proofs/`, three edited source files, tests, the scripts that compare the tokenizer model with Chromium and the html5lib suite, and their results. |
| `compiled-base/` | The inline C made correct on Lean 4.34 to 4.37-rc1; asserts off in the wasm build. | `extras/inline-c-fix.patch` (the same change as `overlay/`), a differential test of the C against the Lean bodies on four toolchains (`extras/cdiff/`), two proof files, the wasm/native tables, and two variants that were measured and not chosen. |
| `probes/` | The first probes of all 21 proposals, and the three judges' own checks. | Small Lean files, scripts and result tables, one folder per proposer or judge. |

## How a spike folder is laid out

- `overlay/` holds every file the spike added or changed, at its path in the repository.
  Copying it over a checkout of `0ccccae` gives the spike's source tree:
  `cp -r spikes/next-step/shared-state/overlay/. .`
- `changes-to-existing-files.patch` is the same change to files that already existed, as a diff.
  New files are only in `overlay/`.
- `extras/` and `results/` are the scripts that drove the spike and what they printed.

## What to know before using it

- Build output was not kept (it was several gigabytes). Each spike builds with `lake build` after
  the overlay is applied; the extra targets are in the overlay's `lakefile.toml`.
- The scripts carry absolute paths of the machine they ran on. Change them before running.
- The spikes' copies of the repository left out `bench/`, `iris/`, `qed64/` and `vir/`.
- The overlays of different spikes each edit `lakefile.toml`, so applying two at once needs the
  targets merged by hand.
- Every timing in the result files is from a 4-vCPU cloud VM: CI machine, ratios only, to be
  re-measured on the reference Mac.
- The written report that ranks these ideas is not in the repository.
