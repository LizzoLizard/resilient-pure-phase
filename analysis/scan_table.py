#!/usr/bin/env python3
"""Print Table 1 (all odd n <= 101, 1 <= t <= 4 improved by Theorems 3.3, 4.2, 4.4, 5.1) and
check the n = 9, 11, 15 headline rows. See analysis/table.py for the definitions."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from table import table_rows

rows = table_rows()
print(f"{'n':>3}  {'class':<13} {'excluded P':>20}  thm   nl gain")
for n, t, kind, P, thm, s in rows:
    cls = f"{t}-resilient" if kind == "res" else f"{t}-CI"
    print(f"{n:>3}  {cls:<13} {P:>20,}  {thm:<4}  -{s // 2}")
assert len({(r[0], r[1], r[2]) for r in rows}) == len(rows) == 49
for key in [(9, 1, "res", 24), (9, 2, "ci", 24), (11, 1, "res", 48), (11, 2, "res", 48),
            (15, 1, "res", 184), (15, 2, "ci", 184)]:
    assert any(r[:4] == key for r in rows), key
print("49 rows; headline rows present. TABLE VERIFIED")
