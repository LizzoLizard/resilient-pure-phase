"""Theorem 4.1, case mu = r of Kasami-Tokura form (i).
In coordinates z = (p, q, rest) the codeword is g = [p = 0] + [q = q*].  Search for a basis
b_1..b_n (the images of e_1..e_n) with g = 1 at 0 and every b_i (t = 1), and also at every
b_i + b_j (t = 2).  Expected: a basis exists for t = 1 (Remark 4.1), none for t = 2 (Theorem 4.1(a))."""
def search(n, r, pairs):
    N = 1 << n
    for qs in range(1, 1 << r):
        def g(z):
            p = z & ((1 << r) - 1); q = (z >> r) & ((1 << r) - 1)
            return (p == 0) ^ (q == qs)
        D = [z for z in range(1, N) if g(z)]
        # greedy DFS for independent set of size n with pair condition
        def indep_add(basis, v):
            # reduce v against echelon list
            for b in basis:
                v = min(v, v ^ b)
            return v
        sol = []
        def dfs(start, chosen, ech):
            if len(chosen) == n:
                sol.append(list(chosen)); return True
            for idx in range(start, len(D)):
                v = D[idx]
                if pairs and any(not g(v ^ c) for c in chosen): continue
                red = indep_add(ech, v)
                if red == 0: continue
                chosen.append(v); ech2 = sorted(ech + [red], reverse=True)
                if dfs(idx + 1, chosen, ech2): return True
                chosen.pop()
            return False
        if dfs(0, [], []):
            return qs, sol[0]
    return None
for n, r in [(6, 3), (7, 3), (8, 3), (8, 4)]:
    print(n, r, "t=1:", search(n, r, False), " t=2:", search(n, r, True))
assert all(search(n, r, False) and search(n, r, True) is None for n, r in [(6, 3), (7, 3), (8, 3), (8, 4)])
print("KT mu = r CHECK OK: occurs for t = 1, excluded for t = 2")
