"""Table 1 data: compute: every odd n <= 101 and 1 <= t <= 4 where Theorems 3.3, 4.2, 4.4 or 5.1
exclude the best classical peak bound.

Baseline peak bound B (the least value max|W_f| can take by classical arguments):
  * resilient: least multiple of s = 2^(t+2) with (2^n - Z) B^2 >= 4^n, Z = sum_{j<=t} C(n,j)
    (Sarkar-Maitra divisibility + Parseval with the forced zeros; Carlet's inequality (57));
  * correlation immune: the same with s = 2^(t+1) and Z = sum_{1<=j<=t} C(n,j).
A theorem "improves" (n, t) if its energy inequality rules out max|W_f| <= B, so that
max|W_f| >= B + s and nl drops by s/2 below the classical bound.
"""
from math import comb, isqrt


def ceil_sqrt_ratio_mult(n, Z, s):
    # least multiple B of s with (2^n - Z) * B^2 >= 4^n
    B = s * max(1, isqrt((4 ** n) // (2 ** n - Z)) // s)
    while (2 ** n - Z) * B * B < 4 ** n:
        B += s
    while B > s and (2 ** n - Z) * (B - s) ** 2 >= 4 ** n:
        B -= s
    return B


def excl_thm33(n, t, P):          # t = 1, P = 8 mod 16, n >= 4
    if t != 1 or P % 16 != 8:
        return False
    N = 2 ** n
    return 5 * N // 8 * P * P + (3 * N // 8 - (n + 1)) * (P - 8) ** 2 < N * N


def excl_thm42(n, t, P):          # k = t + 2 >= 4, P = 2^k mod 2^(k+1)
    k = t + 2; s = 2 ** k
    if k < 4 or P % (2 * s) != s:
        return False
    N = 2 ** n; M = 2 ** (n - k + 2); Z = 1 + sum(comb(n, j) for j in range(1, t + 1))
    return (N - M) * P * P + (M - Z) * (P - s) ** 2 < N * N


def excl_thm44(n, t, P):          # rank split, P = 2^(t+3) mod 2^(t+4), n >= t + 4
    s0 = 2 ** (t + 2); s1 = 2 * s0
    if P % (2 * s1) != s1 or n < t + 4:
        return False
    N = 2 ** n; M0 = 2 ** (n - t - 1); Z = 1 + sum(comb(n, j) for j in range(1, t + 1))
    # Case A uses Theorem 4.1 with k = t + 3. For t = 1 the Kasami-Tokura form (i) with mu = r
    # is not excluded, so only 2^(n-k+2) - 2^(n-2k+3) = (7/8) M0 points are guaranteed.
    MA = M0 if t >= 2 else 7 * M0 // 8
    EA = (N - MA) * P * P + (MA - Z) * (P - s1) ** 2
    EB = (N - 3 * M0 // 2 - Z) * P * P + 3 * M0 // 2 * (P - s0) ** 2
    EC = (N - 5 * M0 // 4) * P * P + M0 * (P - s0) ** 2 + (M0 // 4 - 1) * (P - s1) ** 2
    return max(EA, EB, EC) < N * N


def excl_thm51(n, t, P):          # t-CI, t >= 2, P = 2^(t+1) mod 2^(t+2)
    s = 2 ** (t + 1)
    if t < 2 or P % (2 * s) != s:
        return False
    N = 2 ** n; M = 3 * 2 ** (n - t - 1); Z = sum(comb(n, j) for j in range(1, t + 1))
    return (N - M) * P * P + (M - Z) * (P - s) ** 2 < N * N




def zeros(n, t, resilient=True):
    return (1 if resilient else 0) + sum(comb(n, j) for j in range(1, t + 1))


def table_rows(nmax=101, tmax=4):
    """Return [(n, t, kind, P, theorem, step)] with kind 'res' or 'ci'."""
    rows = []
    for n in range(5, nmax + 1, 2):
        for t in range(1, tmax + 1):
            if n < t + 4:
                continue
            s = 2 ** (t + 2)
            B = ceil_sqrt_ratio_mult(n, zeros(n, t), s)
            for name, fn in (("3.3", excl_thm33), ("4.2", excl_thm42), ("4.4", excl_thm44)):
                if fn(n, t, B):
                    assert not fn(n, t, B + s), "gain larger than one step"
                    rows.append((n, t, "res", B, name, s))
            if t >= 2:
                s = 2 ** (t + 1)
                B = ceil_sqrt_ratio_mult(n, zeros(n, t, False), s)
                if excl_thm51(n, t, B):
                    assert not excl_thm51(n, t, B + s)
                    rows.append((n, t, "ci", B, "5.1", s))
    return rows
