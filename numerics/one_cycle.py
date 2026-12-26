"""Exact check of Lemma 9 and of the quadratic equation (10) in PROOF.md for random connected graphs with one cycle (power series mod X^N)."""
import random
from fractions import Fraction as F
N = 12; rng = random.Random(2)
mul = lambda a, b: [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(N)]
add = lambda a, b, s=1: [x + s * y for x, y in zip(a, b)]
one = [F(1)] + [F(0)] * (N - 1)
def inv(a):
    r = [1 / a[0]] + [F(0)] * (N - 1)
    for n in range(1, N): r[n] = -r[0] * sum(a[k] * r[n - k] for k in range(1, n + 1))
    return r
def det(M):
    n = len(M); M = [r[:] for r in M]; d = one
    for c in range(n):                           # the diagonal entries stay invertible
        d = mul(d, M[c][c]); t = inv(M[c][c])
        for i in range(c + 1, n):
            f = mul(M[i][c], t)
            for j in range(c, n): M[i][j] = add(M[i][j], mul(f, M[c][j]), -1)
    return d
for trial in range(60):
    p = rng.randrange(1, 6); l = rng.randrange(1, p + 1)
    E = [(i, (i + 1) % l) for i in range(l)] + [(rng.randrange(v), v) for v in range(l, p)]      # E[0] is on the cycle
    b = [F(rng.randrange(-4, 5), 2) for _ in range(p)]; a = [F(rng.randrange(1, 6), 2) for _ in E]
    u = [one] * p; f = [[F(0)] * N] * p
    for _ in range(2 * N):                       # solve (8)
        f = [add([F(0)] * 2 + [w * w * x for x in mul(u[i], u[j])][:N - 2], mul(g, g), -1) for (i, j), w, g in zip(E, a, f)]
        S = [one] * p
        for (i, j), g in zip(E, f): S[i] = add(S[i], g); S[j] = add(S[j], g)
        u = [mul(S[v], inv([F(1), -b[v]] + [F(0)] * (N - 2))) for v in range(p)]
    M = one
    for g in f: M = mul(M, add(one, g))
    for x in u: M = mul(M, inv(x))
    dM = [n * M[n] for n in range(N)]; T = [sum(x[n] for x in u) for n in range(N)]
    assert T == add([F(p)] + [F(0)] * (N - 1), mul(dM, inv(M)), -1)
    def P(sign):
        A = [[[F(int(i == j))] + [F(0)] * (N - 1) for j in range(p)] for i in range(p)]
        for v in range(p): A[v][v][1] -= b[v]
        for k, ((i, j), w) in enumerate(zip(E, a)):
            t = w * (sign if k == 0 else 1); A[i][j][1] -= t; A[j][i][1] -= t
        return det(A)
    s, d = add(P(1), P(-1)), add(P(1), P(-1), -1)
    assert all(16 * x - 8 * y + z == 0 for x, y, z in zip(mul(M, M), mul(s, M), mul(d, d)))
print("Lemma 9 and equation (10): 60 random graphs, exact up to order", N - 1)
