#!/usr/bin/env python3
"""Write paper/table1.tex from analysis/table.py (run from the repository root)."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "analysis"))
from table import table_rows

rows = table_rows()
def fmt(P):
    return "{,}".join(f"{P:,}".split(","))
cells = []
for n, t, kind, P, thm, s in rows:
    cls = f"${t}$-res." if kind == "res" else f"${t}$-CI"
    cells.append(f"${n}$ & {cls} & ${fmt(P)}$ & {thm} & ${s // 2}$")
half = (len(cells) + 1) // 2
left, right = cells[:half], cells[half:]
lines = [r"\begin{tabular}{@{}rlrcr@{\qquad}rlrcr@{}}", r"\toprule",
         r"$n$ & class & $P$ & Thm & gain & $n$ & class & $P$ & Thm & gain \\", r"\midrule"]
for i in range(half):
    r = right[i] if i < len(right) else "& & & &"
    lines.append(f"{left[i]} & {r} \\\\")
lines += [r"\bottomrule", r"\end{tabular}"]
pathlib.Path("paper/table1.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"wrote paper/table1.tex ({len(rows)} rows)")
