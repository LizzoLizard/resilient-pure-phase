#!/usr/bin/env python3
"""A 2-resilient Boolean function on 11 variables with nonlinearity 992 (Maiorana-McFarland).

f(x, y) = phi(y) . x  for x in F_2^6, y in F_2^5, where phi is an injection from F_2^5 into
the vectors of F_2^6 of weight >= 3 (there are 42 of them). Since every phi(y) has weight
>= 3, f is 2-resilient; since phi is injective, every |W_f| is 0 or 2^6 = 64, so
nl(f) = 2^10 - 32 = 992. The script checks both facts by a full Walsh transform.
"""
from itertools import product

K, S = 6, 5
heavy = [v for v in range(1 << K) if bin(v).count("1") >= 3]
assert len(heavy) == 42
phi = heavy[: 1 << S]                      # any 32 distinct heavy vectors
n = K + S
N = 1 << n
f = [0] * N
for y in range(1 << S):
    for x in range(1 << K):
        f[(y << K) | x] = bin(phi[y] & x).count("1") & 1

# fast Walsh-Hadamard transform of (-1)^f
w = [1 - 2 * b for b in f]
h = 1
while h < N:
    for i in range(0, N, 2 * h):
        for j in range(i, i + h):
            a, b = w[j], w[j + h]
            w[j], w[j + h] = a + b, a - b
    h *= 2

assert sum(v * v for v in w) == N * N                       # Parseval
assert all(w[a] == 0 for a in range(N) if bin(a).count("1") <= 2), "not 2-resilient"
peak = max(abs(v) for v in w)
nl = N // 2 - peak // 2
print(f"n = {n}: 2-resilient, max |W| = {peak}, nl = {nl}")
assert nl == 992
print("OK: nl_{2-res}(11) >= 992")
