"""Writes the LaTeX rows of the table of searches from the files in output/searches/ (one result line per file)."""
import re, glob, sys
NAME = {"gelu": "GELU", "silu": "SiLU", "tanh": r"$\tanh$", "swiglu": "SwiGLU", "geglu": "GeGLU"}
ORDER = ["gelu", "silu", "tanh", "swiglu", "geglu"]
rows, tot_found, tot_inside, tot_starts = [], 0, 0, 0
for f in glob.glob("output/searches/*.txt"):
    text = open(f).read().strip()
    if not text:
        continue                                             # a run that has not finished
    line = text.splitlines()[-1]
    m = re.match(r"(\w+) L=(\d+) d=(\d+) m=(\d+) din=\d+ dout=\d+ eps=[\d.]+: parameters (\d+), starts (\d+), "
                 r"same function (\d+): (\{.*\}); teacher against itself: inside", line)
    assert m, (f, line)
    kind, L, d, mm, P, starts, found, counts = m.groups()
    counts = eval(counts); inside = counts.get("inside", 0)
    assert sum(counts.values()) == int(found)
    rows.append((ORDER.index(kind), int(L), int(mm), kind, int(d), int(P), int(starts), int(found), inside))
    tot_found += int(found); tot_inside += inside; tot_starts += int(starts)
rows.sort()
out = []
for (_, L, mm, kind, d, P, starts, found, inside) in rows:
    out.append(f"{NAME[kind]} & ${L}$ & ${d}$ & ${mm}$ & ${P}$ & ${starts}$ & ${found}$ & ${inside}$ \\\\")
print("\n".join(out)); print(f"rows {len(rows)}, starts {tot_starts}, found {tot_found}, inside {tot_inside}")
