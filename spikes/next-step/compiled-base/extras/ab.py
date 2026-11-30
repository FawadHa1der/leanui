# ab.py <rounds> name=cmd ... : interleaved rounds of leanui-perf builds; medians per op, ratios against the first
import subprocess, sys, re, statistics, math
rounds = int(sys.argv[1]); vs = [a.split("=", 1) for a in sys.argv[2:]]
res = {n: {} for n, _ in vs}
for k in range(rounds):
    for n, cmd in vs:
        out = subprocess.run(cmd.split(), capture_output=True, text=True).stdout
        sec = ""
        for l in out.split("\n"):
            if "lazy rows" in l: sec = "lazy"
            elif "eager rows" in l: sec = "eager"
            m = re.match(r"^\s+(\w+)\s+([\d.e-]+) ms", l)
            if m and sec: res[n].setdefault(sec + ":" + m.group(1), []).append(float(m.group(2)))
ops = list(res[vs[0][0]].keys())
med = {n: {o: statistics.median(res[n][o]) for o in ops} for n, _ in vs}
print("| op | " + " | ".join(n for n, _ in vs) + " |"); print("|---|" + "--:|" * len(vs))
for o in ops:
    print("| " + o + " | " + " | ".join(f"{med[n][o]:.3f} ({med[n][o]/med[vs[0][0]][o]:.2f}x)" for n, _ in vs) + " |")
for sec in ("lazy", "eager"):
    so = [o for o in ops if o.startswith(sec)]
    print(f"| geomean {sec} vs first | " + " | ".join(f"{math.exp(sum(math.log(med[n][o]/med[vs[0][0]][o]) for o in so)/len(so)):.3f}x" for n, _ in vs) + " |")
print("rounds", rounds)
