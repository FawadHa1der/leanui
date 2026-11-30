#!/usr/bin/env python3
"""Maintenance check: benign layout edits (no behaviour change). Which proofs still build unchanged:
the spike's (located by id / by behaviour) vs the probe's positional ones (kids[2], gridCell path)?"""
import subprocess, os, json, shutil, time, sys
S = os.path.dirname(os.path.abspath(__file__)); R = S + "/repo2"
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.0/bin") + ":" + os.environ["PATH"])
ROSTER, TODO = "examples/Roster.lean", "examples/TodoMVC.lean"
E = [
 ("L1", ROSTER, "wrap the result panel and the grid in <div class=board>",
  "    {resultView m}\n    {grid m.problem m.result}\n", "    <div class=\"board\">\n      {resultView m}\n      {grid m.problem m.result}\n    </div>\n"),
 ("L2", ROSTER, "a new paragraph between the header and the controls",
  "    <section class=\"controls\">", "    <p class=\"hint\">New here? Pick a preset.</p>\n    <section class=\"controls\">"),
 ("L3", ROSTER, "a <caption> as the table's first child",
  "      <thead>\n        <tr>\n          <th class=\"corner\" />", "      <caption>Who can do what</caption>\n      <thead>\n        <tr>\n          <th class=\"corner\" />"),
 ("L4", ROSTER, "the tick wrapped in a <span> inside the cell's button",
  '{if works then "✓" else ""}</button>', '<span class="tick">{if works then "✓" else ""}</span></button>'),
 ("L5", ROSTER, "id and class of the result panels swapped in order, a title attribute added to the legend",
  '<p class="legend">', '<p class="legend" title="Legend">'),
 ("L6", TODO, "a drag handle element added to each row",
  "      <label onDblClick={.edit t.id}>{t.title}</label>", "      <span class=\"handle\" />\n      <label onDblClick={.edit t.id}>{t.title}</label>"),
 ("L7", TODO, "the footer's count wrapped in a <div>",
  "<span class=\"todo-count\"><strong>{active}</strong>{if active == 1 then \" item left\" else \" items left\"}</span>",
  "<div class=\"left\"><span class=\"todo-count\"><strong>{active}</strong>{if active == 1 then \" item left\" else \" items left\"}</span></div>"),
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
json.dump(res, open(S + "/layout-results.json", "w"), ensure_ascii=False, indent=1)
