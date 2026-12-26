"""K_{2,k}, all middle potentials equal: fixed al_i*be_i=c_i, sum al_i=s, sum be_i=t should be a family with constant DOS. Exact rational moments."""
from fractions import Fraction as F
def moments(bu,bv,bm,al,be,K):
    N=K+2;k=len(bm)
    def inv(d):
        r=[F(0)]*N; r[0]=1/d[0]
        for n in range(1,N): r[n]=-sum(d[j]*r[n-j] for j in range(1,n+1))*r[0]
        return r
    def green(b,T):
        d=[F(0)]*N; d[0]=F(1); d[1]=-b
        for w,m in T:
            for n in range(1,N): d[n]-=w*m[n-1]
        return [F(0)]+inv(d)[:-1]
    Z=[F(0)]*N; ux=[Z]*k; vx=[Z]*k
    for _ in range(N//2+2):
        xu=[green(bm[i],[(be[i],vx[i])]) for i in range(k)]; xv=[green(bm[i],[(al[i],ux[i])]) for i in range(k)]
        ux=[green(bu,[(al[j],xu[j]) for j in range(k) if j!=i]) for i in range(k)]; vx=[green(bv,[(be[j],xv[j]) for j in range(k) if j!=i]) for i in range(k)]
    G=[green(bu,list(zip(al,xu))),green(bv,list(zip(be,xv)))]+[green(bm[i],[(al[i],ux[i]),(be[i],vx[i])]) for i in range(k)]
    return [sum(g[n+1] for g in G) for n in range(K+1)]
# rational points on {al1+al2+al3=s, c1/al1+c2/al2+c3/al3=t}: c=(1,1,1): (1,2,3) -> s=6,t=11/6 ; another rational point found by search
import itertools
c=(1,1,1); s=F(6); t=F(11,6); pts=set()
for d in range(1,60):
    for n in range(1,6*d):
        x=F(n,d); r=s-x; u=t-1/x
        if u<=0: continue
        # y+z=r, 1/y+1/z=u -> yz=r/u
        q=r/u; D=r*r-4*q
        if D<0: continue
        import math
        a,b=D.numerator,D.denominator
        if math.isqrt(a)**2==a and math.isqrt(b)**2==b:
            y=(r+F(math.isqrt(a),math.isqrt(b)))/2; z=r-y
            if y>0 and z>0: pts.add(tuple(sorted((x,y,z))))
pts=sorted(pts); print('rational points up to order:',[tuple(map(str,p)) for p in pts][:6])
B=dict(bu=F(1,3),bv=F(-2,5),bm=[F(1,7)]*3,K=14); ref=None
for p in pts[:5]:
    m=moments(al=list(p),be=[1/x for x in p],**B); ref=ref or m; print(tuple(map(str,p)),'same DOS moments 0..14:',m==ref)
m=moments(al=[F(1),F(2),F(3)],be=[F(1),F(1,2),F(1,4)],**B); print('control (other weights) equal?',m==ref)
