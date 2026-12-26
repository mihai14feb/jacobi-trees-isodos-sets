"""K_{2,3} (hubs u,v ; middle vertices x_i with b_i, weights al_i to u, be_i to v).
All parameter sets with the same signed data come from splitting the zeros of N_u*N_v. Compare their DOS moments."""
import itertools, sys
from mpmath import mp, mpf, polyroots, mpc
mp.dps=40
def moments(bu,bv,bm,al,be,K):
    # closed walks on the universal cover via series of the m-functions (weights = a^2)
    N=K+2
    mulS=lambda x,y:[sum(x[i]*y[n-i] for i in range(n+1)) for n in range(N)]
    def inv(d):
        r=[mpf(0)]*N; r[0]=1/d[0]
        for n in range(1,N): r[n]=-sum(d[k]*r[n-k] for k in range(1,n+1))*r[0]
        return r
    def green(b,terms): # t/(1-b t - t*sum w m)
        d=[mpf(0)]*N; d[0]=mpf(1); d[1]=-b
        for w,m in terms:
            for n in range(1,N): d[n]-=w*m[n-1]
        return [mpf(0)]+inv(d)[:-1]
    Z=[mpf(0)]*N; xu=[Z]*3; xv=[Z]*3; ux=[Z]*3; vx=[Z]*3  # xu[i]: m at x_i with u removed, ux[i]: m at u with x_i removed
    for _ in range(N):
        xu=[green(bm[i],[(be[i],vx[i])]) for i in range(3)]; xv=[green(bm[i],[(al[i],ux[i])]) for i in range(3)]
        ux=[green(bu,[(al[j],xu[j]) for j in range(3) if j!=i]) for i in range(3)]
        vx=[green(bv,[(be[j],xv[j]) for j in range(3) if j!=i]) for i in range(3)]
    G=[green(bu,[(al[j],xu[j]) for j in range(3)]),green(bv,[(be[j],xv[j]) for j in range(3)])]+[green(bm[i],[(al[i],ux[i]),(be[i],vx[i])]) for i in range(3)]
    return [sum(g[k+1] for g in G) for k in range(K+1)]
def pmul(a,b):
    r=[mpf(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
ev=lambda p,x: sum(c*x**(len(p)-1-i) for i,c in enumerate(p))
def hub(b,bm,w):  # monic N = (z-b)A - sum w_i prod_{j!=i}(z-bm_j)
    A=[mpf(1)]
    for x in bm: A=pmul(A,[mpf(1),-x])
    N=pmul([mpf(1),-b],A)
    for i in range(3):
        q=[mpf(1)]
        for j in range(3):
            if j!=i: q=pmul(q,[mpf(1),-bm[j]])
        for k,c in enumerate(q): N[len(N)-len(q)+k]-=w[i]*c
    return N
bu,bv,bm=mpf('0.3'),mpf('-0.7'),[mpf(-2),mpf('0.5'),mpf('1.9')]; al=[mpf('0.8'),mpf('1.3'),mpf('0.4')]; be=[mpf('1.1'),mpf('0.6'),mpf('0.9')]
K=16
M0=moments(bu,bv,bm,al,be,K); Z=[x.real for x in polyroots(hub(bu,bm,al),maxsteps=500,extraprec=200)+polyroots(hub(bv,bm,be),maxsteps=500,extraprec=200)]
Z=[mpf(z) for z in Z]; n=0
for S in itertools.combinations(range(8),4):
    if 0 not in S: continue
    Nu=[mpf(1)]; Nv=[mpf(1)]
    for i in range(8):
        if i in S: Nu=pmul(Nu,[mpf(1),-Z[i]])
        else: Nv=pmul(Nv,[mpf(1),-Z[i]])
    f=lambda i:(bm[i]-bm[(i+1)%3])*(bm[i]-bm[(i+2)%3])
    a2=[-ev(Nu,bm[i])/f(i) for i in range(3)]; b2=[-ev(Nv,bm[i])/f(i) for i in range(3)]
    bu2=sum(Z[i] for i in S)-sum(bm); bv2=sum(Z[i] for i in range(8) if i not in S)-sum(bm)
    M=moments(bu2,bv2,bm,a2,b2,K); d=[k for k in range(K+1) if abs(M[k]-M0[k])>mpf(10)**-25]
    n+=1; print(S,'positive' if min(a2+b2)>0 else 'signs  ','first differing moment:',d[0] if d else None, mp.nstr(M[d[0]]-M0[d[0]],6) if d else '')
print(n)
