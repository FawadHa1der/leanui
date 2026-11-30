#!/usr/bin/env python3
"""Mutation check for the screen-theorems spike. For each seeded view bug: do the screen/lazy
theorems still build, does the native TodoMVC suite pass, does tests/browser/roster.mjs pass
(server-driven session, headless Chromium)?  usage: mutate.py [ids...]"""
import subprocess, sys, os, json, time, shutil, signal
S = os.path.dirname(os.path.abspath(__file__)); R = S + "/repo"
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.0/bin") + ":" + os.environ["PATH"],
           PLAYWRIGHT_BROWSERS_PATH="/opt/pw-browsers", LEANUI_PLAYWRIGHT_FROM="/opt/node22/lib/node_modules/playwright")
ROSTER, TODO = "examples/Roster.lean", "examples/TodoMVC.lean"
M = [
 ("M1", ROSTER, "wrong shift index in a cell's tick", "cell p i s (works == some s)", "cell p i s (works == some (s + 1))"),
 ("M2", ROSTER, "result classes swapped (staffed <-> impossible)", None, None),
 ("M3", ROSTER, "off-by-one row for the ticks", "let works := roster.bind (·[i]?) |>.join", "let works := roster.bind (·[i + 1]?) |>.join"),
 ("M4", TODO, "delete button sends .destroy (t.id + 1)", "onClick={.destroy t.id}", "onClick={.destroy (t.id + 1)}"),
 ("M5", TODO, "lazy row: draft left out of the deps", "keyedLazy (toString t.id) (t.title, t.completed, draft)", "keyedLazy (toString t.id) (t.title, t.completed)"),
 ("M6", ROSTER, "tick text inverted", '{if works then "✓" else ""}</button>', '{if works then "" else "✓"}</button>'),
 ("M7", ROSTER, "class `works` set from `can` (CSS-only bug)", "class:works={works}", "class:works={can}"),
 ("M8", ROSTER, "Gets row counts the next shift", "(roster.getD []).count (some s)", "(roster.getD []).count (some (s + 1))"),
 ("M9", ROSTER, "violator highlight ignores canWork", "(isAble && T.contains s && p.canWork i s)", "(isAble && T.contains s)"),
 ("M10", ROSTER, "cell click sends .toggle s i (swapped)", "onClick={.toggle i s}", "onClick={.toggle s i}"),
 ("M11", TODO, "counter shows completed instead of active", "<strong>{active}</strong>", "<strong>{completed}</strong>"),
 ("M12", ROSTER, "a second node with id=result (in the legend)", '<p class="legend">', '<p id="result" class="legend">'),
]
def sh(cmd, timeout=900):
    p = subprocess.run(cmd, shell=True, cwd=R, env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr
def restore():
    shutil.copy(S + "/Roster.lean.orig", R + "/" + ROSTER); shutil.copy(S + "/TodoMVC.lean.orig", R + "/" + TODO)
def apply(m):
    mid, f, _, a, b = m
    src = open(R + "/" + f).read()
    if mid == "M2":
        assert src.count('class="result staffed"') == 1 and src.count('class="result impossible"') == 1
        src = src.replace('class="result staffed"', 'class="result @@"').replace('class="result impossible"', 'class="result staffed"').replace('class="result @@"', 'class="result impossible"')
    else:
        assert src.count(a) == 1, (mid, src.count(a))
        src = src.replace(a, b)
    open(R + "/" + f, "w").write(src)
def proofs():
    t = time.time(); rc, out = sh("lake build RosterScreen TodoMVCScreen LazyProofs")
    errs = [l for l in out.splitlines() if "error" in l and ".lean" in l]
    return rc == 0, round(time.time() - t, 1), [e.split("examples/")[-1][:110] for e in errs][:4]
def native():
    rc, out = sh("lake build leanui-todomvc-tests")
    if rc != 0: return None, "build failed: " + out[-300:]
    rc, out = sh(".lake/build/bin/leanui-todomvc-tests", 300)
    return rc == 0, out.strip().splitlines()[-1][:200] if out.strip() else ""
def browser(port):
    rc, out = sh("lake build spike-server")
    if rc != 0: return None, "build failed: " + out[-300:]
    srv = subprocess.Popen([R + "/.lake/build/bin/spike-server", str(port)], cwd=R, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        time.sleep(0.8)
        rc, out = sh(f"timeout 240 node tests/browser/roster.mjs http://127.0.0.1:{port}/roster/server chromium", 300)
        try:
            j = json.loads(out[:out.rindex("}") + 1]); failed = [c["name"] for c in j["failed"]]; passed = j["passed"]; errs = j["errors"]
        except Exception: failed, passed, errs = ["(no JSON: " + out[-200:] + ")"], 0, []
        return rc == 0, {"passed": passed, "failed": failed[:6], "nfailed": len(failed), "errors": errs[:2]}
    finally:
        srv.send_signal(signal.SIGTERM); 
        try: srv.wait(5)
        except Exception: srv.kill()
want = sys.argv[1:]
res = []
restore()
if not want or "base" in want:
    row = {"id": "base", "what": "unmodified", "proofs": proofs(), "native_todomvc": native(), "browser_roster": browser(5400)}
    print(json.dumps(row, ensure_ascii=False), flush=True); res.append(row)
port = 5401
for m in M:
    if want and m[0] not in want: continue
    restore(); apply(m)
    row = {"id": m[0], "file": m[1], "what": m[2], "proofs": proofs()}
    row["native_todomvc"] = native() if m[1] == TODO else "n/a"
    row["browser_roster"] = browser(port) if m[1] == ROSTER else "n/a"
    port += 1
    print(json.dumps(row, ensure_ascii=False), flush=True); res.append(row)
restore()
sh("lake build RosterScreen TodoMVCScreen LazyProofs spike-server leanui-todomvc-tests")
json.dump(res, open(S + "/mutation-results.json", "w"), ensure_ascii=False, indent=1)
