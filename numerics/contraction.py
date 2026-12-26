"""Exact check of identity (4) in PROOF.md for random multigraphs, rational angles, directions and signs."""
import random
from fractions import Fraction as F
rng = random.Random(1)
def inv(M):
    n = len(M); A = [list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0); A[c], A[p] = A[p], A[c]
        t = A[c][c]; A[c] = [x / t for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                t = A[i][c]; A[i] = [x - t * y for x, y in zip(A[i], A[c])]
    return [r[n:] for r in A]
def ham(p, E, b, a):
    H = [[F(0)] * p for _ in range(p)]
    for i in range(p): H[i][i] += b[i]
    for (i, j), t in zip(E, a): H[i][j] += t; H[j][i] += t
    return H
tr = lambda A, B: sum(A[i][j] * B[j][i] for i in range(len(A)) for j in range(len(A)))
R_ = lambda: F(rng.randrange(-9, 10), rng.randrange(1, 6))
count = 0
for trial in range(300):
    p = rng.randrange(1, 5)                      # vertices of G; x = 0; y = p in G'
    E1 = [(rng.randrange(p + 1), rng.randrange(p + 1)) for _ in range(rng.randrange(1, 8))]   # edges of G' without f
    hat = lambda v: 0 if v == p else v
    E = [(hat(i), hat(j)) for i, j in E1]
    m = rng.randrange(2, 6); k = rng.randrange(1, m); n2 = m * m + k * k
    c1, c2 = F(m * m - k * k, n2), F(2 * m * k, n2)
    kk = [F(1)] * (p + 1); kk[0], kk[p] = c1, c2
    ta = [F(0)] * (p + 1); ta[0], ta[p] = -c2 / c1, c1 / c2
    b = [R_() for _ in range(p)]; a = [rng.choice([-1, 1]) * F(rng.randrange(1, 9)) for _ in E]; B = F(rng.randrange(20, 40))
    be = [R_() for _ in range(p)]; al = [R_() for _ in E]; om, et, z = R_(), R_(), F(rng.randrange(100, 200), 7)
    def lift(bx, B_, rot):                       # block bx psi psi^T + B_ n n^T + rot (psi n^T + n psi^T)
        psi, n = (c1, c2), (-c2, c1)
        M = lambda i, j: bx * psi[i] * psi[j] + B_ * n[i] * n[j] + rot * (psi[i] * n[j] + n[i] * psi[j])
        return M(0, 0), M(1, 1), M(0, 1)
    def full(b_, a_, bx, B_, rot):
        X, Y, f = lift(bx, B_, rot)
        return ham(p + 1, [(0, p)] + E1, [X] + b_[1:] + [Y], [f] + [t / (kk[i] * kk[j]) for (i, j), t in zip(E1, a_)])
    sg = [ta[i] + ta[j] for i, j in E1]
    H1 = full(b, a, b[0], B, F(0)); D1 = full(be, [x - om * y * s for x, y, s in zip(al, a, sg)], be[0], et, om * (b[0] - B))
    left = tr(inv([[z * (i == j) - H1[i][j] for j in range(p + 1)] for i in range(p + 1)]), D1)
    nu = lambda x: sum(2 * t * ta[i] * ta[j] for (i, j), t in zip(E1, x))
    def h(x):
        r = [F(0)] * p
        for (i, j), t in zip(E1, x): r[hat(i)] += t * ta[j]; r[hat(j)] += t * ta[i]
        return r
    H = ham(p, E, b, a); D = ham(p, E, be, al); R = inv([[z * (i == j) - H[i][j] for j in range(p)] for i in range(p)])
    dot = lambda u, v: sum(x * y for x, y in zip(u, v)); mv = lambda M, v: [dot(r, v) for r in M]
    rho = mv(R, h(a)); Q = z - B - nu(a) - dot(h(a), rho)
    Xs = {0: [F(0)] * p, p: [F(0)] * p}
    for (i, j), t in zip(E1, a):
        if i in Xs: Xs[i][hat(j)] += t
        if j in Xs: Xs[j][hat(i)] += t
    mm = [(1 + ta[0] ** 2) * u + (1 + ta[p] ** 2) * v for u, v in zip(Xs[0], Xs[p])]
    W = -nu([x * y for x, y in zip(a, sg)]) - 2 * h(a)[0] - 2 * dot(mm, rho)
    right = et + om * W + Q * tr(R, D) + nu(al) + 2 * dot(rho, h(al)) + dot(rho, mv(D, rho))
    assert Q * left == right; count += 1
print("identity (4):", count, "random cases, all exact")
