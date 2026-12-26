"""Rank of the span of {G_v} u {a_e G_e} (series in t=1/z mod P): rank p+q <=> IsoDOS fibre is locally finite."""
import random, itertools, sys
P=(1<<61)-1
def mul(a,b,N):
    r=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): r[i+j]+=x*b[j]
    return [x%P for x in r]
def inv1(a,N): # a[0]=1
    r=[0]*N; r[0]=1
    for n in range(1,N): r[n]=(-sum(a[k]*r[n-k] for k in range(1,n+1)))%P
    return r
def rankmod(M):
    M=[r[:] for r in M]; rk=0
    for c in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][c]%P),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; iv=pow(M[rk][c],P-2,P); M[rk]=[x*iv%P for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]:
                f=M[i][c]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[rk])]
        rk+=1
        if rk==len(M): break
    return rk
def funcs(p,edges,N,b=None,w=None):
    """w=a^2; loops allowed (a loop gives two arcs)."""
    q=len(edges); b=b or [random.randrange(P) for _ in range(p)]; w=w or [random.randrange(1,P) for _ in range(q)]
    arcs=[]
    for e,(i,j) in enumerate(edges): arcs+=[(i,j,e),(j,i,e)]   # arc 2e, 2e+1 mutual reverses
    out=[[k for k,a in enumerate(arcs) if a[0]==v] for v in range(p)]
    m=[[0]*N for _ in arcs] # m = t*(...)
    def denom(v,skip):
        d=[0]*N; d[0]=1; d[1]=(d[1]-b[v])%P
        for k in out[v]:
            if k==skip: continue
            for n in range(1,N): d[n]=(d[n]-w[arcs[k][2]]*m[k][n-1])%P
        return d
    for _ in range(N//2+2):
        m=[[0]+inv1(denom(a[1],k^1),N)[:-1] for k,a in enumerate(arcs)]
    G=[[0]+inv1(denom(v,None),N)[:-1] for v in range(p)]
    E=[[w[e]*x%P for x in mul(G[i],m[2*e],N)] for e,(i,j) in enumerate(edges)]
    return G+E
def rk(p,edges,N=None,**k):
    N=N or 3*(p+len(edges))+8
    return rankmod(funcs(p,edges,N,**k))
if __name__=='__main__':
    T={'edge K2':(2,[(0,1)]),'path4':(4,[(0,1),(1,2),(2,3)]),'C3':(3,[(0,1),(1,2),(2,0)]),'C5':(5,[(i,(i+1)%5) for i in range(5)]),
     'C3+pendant':(4,[(0,1),(1,2),(2,0),(0,3)]),'C3+2 pendants':(5,[(0,1),(1,2),(2,0),(0,3),(1,4)]),'C3+path2':(5,[(0,1),(1,2),(2,0),(0,3),(3,4)]),
     'rose2':(1,[(0,0),(0,0)]),'rose3':(1,[(0,0)]*3),'theta':(2,[(0,1)]*3),'dumbbell':(2,[(0,0),(0,1),(1,1)]),
     'bowtie':(5,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]),'K4':(4,list(itertools.combinations(range(4),2))),'K4-e':(4,[(0,1),(0,2),(1,2),(1,3),(2,3)]),
     'K23':(5,[(i,j) for i in (0,1) for j in (2,3,4)]),'K33':(6,[(i,j) for i in (0,1,2) for j in (3,4,5)]),
     'dumbbell long':(5,[(0,0),(0,1),(1,2),(2,3),(3,4),(4,4)]),'rose2+star3':(4,[(0,0),(0,0),(0,1),(0,2),(0,3)]),
     'rose2+path3':(4,[(0,0),(0,0),(0,1),(1,2),(2,3)]),'theta+tree':(6,[(0,1)]*3+[(0,2),(2,3),(2,4),(1,5)])}
    for n,(p,e) in T.items(): print(f'{n:16s} p={p} q={len(e)} betti={len(e)-p+1} rank={rk(p,e)} full={p+len(e)}',flush=True)
