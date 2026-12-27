"""Finite tests for the spectral-shift theorem.
Use integer matrices modulo 10007 for the minor and alternating-tensor
identities. The interval endpoints and component degrees are tested exactly.
"""
from itertools import permutations,combinations
from collections import defaultdict
import numpy as np
p=10007
def inv(x):
    return pow(int(x),-1,p)
def sign(v):
    return (-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
def mat(n):
    return np.eye(n,dtype=np.int64)
def blocks(A,d):
    return A.reshape(d,d,d,d).transpose(1,3,0,2)
def tH(A,d):
    return A.reshape(d,d,d,d).transpose(2,1,0,3).reshape(d*d,d*d)
def qminor(L,d,i,z):
    out=np.zeros((d,d),dtype=np.int64)
    factors=[blocks(L(z-j),d) for j in range(i)]
    for order in permutations(range(i)):
        A=mat(d)
        for j,k in enumerate(order):
            A=A@factors[j][k,j]%p
        out=(out+sign(order)*A)%p
    assert np.array_equal(out,np.diag(np.diag(out)))
    return np.diag(out).tolist()
def dual_and_minor(d,s):
    I=mat(d*d)
    P=I.reshape(d,d,d,d).transpose(1,0,2,3).reshape(d*d,d*d)
    Omega=tH(P,d)
    U=lambda t: (I+inv(t)*Omega)%p
    W=lambda t: (I-inv(t)*P)%p
    assert np.array_equal(U(s)@tH(W(s+d),d)%p,I)
    assert np.array_equal(W(s)@tH(U(s),d)%p,(1-inv(s*s))*I%p)
    checks=0
    for is_vec,L in [(True,U),(False,W)]:
        minors=[[1]*d]
        for i in range(1,d+1):
            x=qminor(L,d,i,s+i-1)
            y=qminor(L,d,i-1,s+i-1)
            minors.append([u*inv(v)%p for u,v in zip(x,y)])
        for i in range(1,d):
            for j in range(1,d+1):
                got=minors[i][j-1]*inv(minors[i+1][j-1])%p
                target=1
                if is_vec:
                    if j==i:target=1+inv(s+j-1)
                    if j-1==i:target=inv(1+inv(s+j-1))
                else:
                    if j==i:target=inv(1+inv(s))
                    if j-1==i:target=1+inv(s-1)
                assert got==target%p,(d,s,i,j,is_vec,got,target)
                checks+=1
    return checks
def sparse(x):
    return {k:v%p for k,v in x.items() if v%p}
def wedge(d,s):
    checks=0
    for n in range(1,d):
        for J in combinations(range(d),n):
            K=tuple(i for i in range(d) if i not in J)
            for b in range(d):
                z={perm+(b,):sign(perm) for perm in permutations(J)}
                for j in reversed(range(n)):
                    y=defaultdict(int,z)
                    for word,value in z.items():
                        u=list(word)
                        u[j],u[-1]=u[-1],u[j]
                        y[tuple(u)]-=value*inv(s+j)
                    z=sparse(y)
                want=defaultdict(int)
                def emit(C,v,val):
                    J2=tuple(k for k in range(d) if k not in C)
                    for w in permutations(J2):
                        want[w+(v,)]+=sign(w)*sign(J2+C)*sign(J+K)*val
                emit(K,b,1-inv(s))
                if b in K:
                    for i in range(d):
                        C=tuple(i if t==b else t for t in K)
                        if len(set(C))==len(C):
                            emit(tuple(sorted(C)),i,sign(C)*inv(s))
                assert z==sparse(want),(d,s,n,J,b)
                checks+=1
    return checks
def degrees(d):
    checks=0
    for mask in range(1,2**d):
        S=[j for j in range(d) if mask>>j&1]
        reaches={0}
        for _ in range(d):
            for j in S:
                if j in reaches or (j-1)%d in reaches:
                    reaches.update([j,(j-1)%d])
        assert (len(reaches)==d)==(len(S)>=d-1)
        if len(reaches)==d:continue
        h={}
        root={}
        for i in range(d):
            t=0
            while (i-t)%d in S:t+=1
            h[i]=t
            root[i]=(i-t)%d
        def wt(r,b):
            x,y=(b-r)%d,b%d
            return 0 if root[x]==root[y] else 1+h[x]+h[y]
        for i in range(1,d):
            for b in range(d):
                assert wt(i,b)==wt(d-i,b+d-i)
        for s in S:
            count=sum(root[i]==root[s] for i in range(d))
            for deg in [[wt(j-1,s-1)-wt(j,s) for j in range(1,d+1)],
                        [wt(j,s+j-1)-wt(j-1,s+j-1) for j in range(1,d+1)]]:
                assert set(deg)<={0,-1} and deg.count(0)==count
                checks+=len(deg)
    return checks
def transpose_threshold(d):
    best=d
    tested=0
    for mask in range(1,2**d,2):
        S={j for j in range(d) if mask>>j&1}
        T=S|{(1-j)%d for j in S}
        if len(T)>=d-1:
            best=min(best,len(S))
        tested+=1
    assert best==d//2
    return tested
if __name__=='__main__':
    pairs=[(d,k*inv(2)%p) for d in range(3,7) for k in [-1,1,11]]
    print('Dual identities',2*len(pairs),'minor ratios',
          sum(dual_and_minor(d,s) for d,s in pairs),'PASS')
    print('Exterior columns',sum(wedge(d,s) for d,s in pairs),'PASS')
    print('Component degrees',sum(degrees(d) for d in range(3,12)),'PASS')

    print('Transposition orbit subsets',sum(transpose_threshold(d) for d in range(3,13)),'PASS')