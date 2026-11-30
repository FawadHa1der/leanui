#!/usr/bin/env python3
"""Maintenance check: benign layout edits (no behaviour change). Which proofs still build unchanged:
the spike's (located by id / by behaviour) vs the probe's positional ones (kids[2], gridCell path)?"""
import subprocess, os, json, shutil, time, sys
S = os.path.dirname(os.path.abspath(__file__)); R = S + "/repo2"
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.0/bin") + ":" + os.environ["PATH"])
ROSTER, TODO = "examples/Roster.lean", "examples/TodoMVC.lean"
E = [
 ("H1", ROSTER, "held-out: the grid drawn before the result panel",
  "    {resultView m}\n    {grid m.problem m.result}\n", "    {grid m.problem m.result}\n    {resultView m}\n"),
 ("H2", ROSTER, "held-out: the staffed panel's paragraphs wrapped in a <div>",
  "      <p class=\"checked\">The checker accepted this answer just now.</p>\n      {notaryView m.notary}\n",
  "      <div class=\"detail\">\n        <p class=\"checked\">The checker accepted this answer just now.</p>\n        {notaryView m.notary}\n      </div>\n"),
 ("H3", ROSTER, "held-out: the ask button moved into a new <div class=actions> with an id on the div",
  "      <button id=\"ask\" class=\"primary\" onClick={.ask}>Can we staff this?</button>",
  "      <div id=\"actions\" class=\"actions\"><button id=\"ask\" class=\"primary\" onClick={.ask}>Can we staff this?</button></div>"),
 ("H4", ROSTER, "held-out: each person's row gets a trailing empty <td class=pad>",
  "            {...shifts.map fun s => cell p i s (works == some s) (isAble && T.contains s && p.canWork i s)}\n",
  "            {...shifts.map fun s => cell p i s (works == some s) (isAble && T.contains s && p.canWork i s)}\n            <td class=\"pad\" />\n"),
 ("H5", TODO, "held-out: the row's edit box wrapped in a <div class=editor>",
  "      <input class=\"edit\" value={d} onInput={.draft} onKeyDown={fun k => some (.editKey k)} onBlur={.commit} />}",
  "      <div class=\"editor\"><input class=\"edit\" value={d} onInput={.draft} onKeyDown={fun k => some (.editKey k)} onBlur={.commit} /></div>}"),
 ("H6", TODO, "held-out: the todo list wrapped in a <div> and the toggle-all moved after it",
  "        <ul class=\"todo-list\">{...rows}</ul>", "        <div class=\"list\"><ul class=\"todo-list\">{...rows}</ul></div>"),
]
def sh(cmd, timeout=900):
    p = subprocess.run(cmd, shell=True, cwd=R, env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr
def restore():
    shutil.copy(S + "/Roster.lean.orig", R + "/" + ROSTER); shutil.copy(S + "/TodoMVC.lean.orig", R + "/" + TODO)
def errs(out): return [l.split("examples/")[-1][:100] for l in out.splitlines() if ": error" in l][:3]
def check():
    rc, out = sh("lake build RosterScreen TodoMVCScreen LazyProofs")
    rc2, out2 = sh(f"lake build Roster RosterProofs TodoMVC TodoMVCProofs && lake env lean {S}/positional-V2.lean")
    rc3, out3 = sh(f"lake env lean {S}/positional-V3.lean") if os.path.exists(S + "/positional-V3.lean") else (None, "")
    return {"spike_proofs": rc == 0, "spike_errors": errs(out), "positional_V2": rc2 == 0, "V2_errors": errs(out2),
            "probe_V3_clicks": None if rc3 is None else rc3 == 0}
res = []
restore(); row = {"id": "base", **check()}; print(json.dumps(row), flush=True); res.append(row)
for (i, f, what, a, b) in E:
    restore(); src = open(R + "/" + f).read(); assert src.count(a) == 1, (i, src.count(a)); open(R + "/" + f, "w").write(src.replace(a, b))
    row = {"id": i, "what": what, **check()}; print(json.dumps(row, ensure_ascii=False), flush=True); res.append(row)
restore()
json.dump(res, open(S + "/layout-heldout-results.json", "w"), ensure_ascii=False, indent=1)
