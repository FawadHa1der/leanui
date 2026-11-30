# editor-ab.py <rounds>: interleaved leanui-editor-perf, base (current inline C) vs fix; median megapixels/s per operation, ratio fix/base
import subprocess, re, statistics, math, sys
W = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-compiled-base"
res = {"base": {}, "fix": {}}
for k in range(int(sys.argv[1])):
    for n in ("base", "fix"):
        out = subprocess.run(["taskset", "-c", "2", f"{W}/b34-{n}/.lake/build/bin/leanui-editor-perf"], capture_output=True, text=True).stdout
        for l in out.split("\n"):
            m = re.match(r"^  (.+?)\s+([\d.]+)\s+([\d.]+)$", l)
            if m and not m.group(1).startswith("operation"):
                res[n].setdefault(m.group(1) + " @1MP", []).append(float(m.group(2)))
                res[n].setdefault(m.group(1) + " @12MP", []).append(float(m.group(3)))
ops = list(res["base"].keys()); rs = []
print("| operation | base MP/s | fix MP/s | fix/base |"); print("|---|--:|--:|--:|")
for o in ops:
    b = statistics.median(res["base"][o]); f = statistics.median(res["fix"][o]); rs.append(f / b)
    print(f"| {o} | {b:.1f} | {f:.1f} | {f/b:.2f} |")
print(f"geomean fix/base throughput {math.exp(sum(math.log(r) for r in rs)/len(rs)):.3f} (min {min(rs):.2f}, max {max(rs):.2f}), rounds {sys.argv[1]}")
