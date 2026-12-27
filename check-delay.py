"""Verify the separating flattening in a product with modular swaps."""
import numpy as np
from itertools import product
rng=np.random.default_rng(271226)
prime=3
def rank(M):
    A=M.copy()%prime
    h=0
    for j in range(A.shape[1]):
        rows=np.flatnonzero(A[h:,j])
        if not rows.size:continue
        i=h+int(rows[0])
        A[[h,i]]=A[[i,h]]
        A[h]=A[h]*pow(int(A[h,j]),-1,prime)%prime
        A[h+1:]=(A[h+1:]-A[h+1:,j,None]*A[h])%prime
        h+=1
        if h==len(A):break
    return h
def generic(r):
    while True:
        M=rng.integers(0,prime,(r,r),dtype=np.int64)
        if rank(M)==r:return M
def stack(A,B,d):
    a=len(A)//d;b=len(B)//d
    return (np.einsum('xziw,ywjv->xyzijv',A.reshape(a,d,a,d),
              B.reshape(b,d,b,d))%prime).reshape(a*b*d,-1)
def strip(A,d,n):
    h=len(A)//d
    T=np.eye(h,dtype=np.int64).reshape(h,1,h,1)
    for j in range(n):
        T=(np.einsum('xzyv,yaih->xazihv',A.reshape(h,d,h,d),T)%prime).reshape(h,d**(j+1),h,d**(j+1))
    return T.transpose(2,1,3,0).reshape(h*d**n,-1)
def test(d,dims):
    n=len(dims)-1
    P=np.eye(d*d,dtype=np.int64).reshape(d,d,d,d).transpose(1,0,2,3).reshape(d*d,d*d)
    W=generic(d*dims[0])
    for r in dims[1:]:
        W=stack(stack(W,P,d),generic(d*r),d)
    M=strip(W,d,n)
    r=rank(M)
    assert r==np.prod(dims),(d,dims,r)
    return M.size
if __name__=='__main__':
    cases=[(3,(2,1)),(3,(2,3)),(3,(1,2,3)),(3,(2,2,2)),
           (3,(1,1,2,1)),(2,(2,2,2,2)),(4,(1,2,1))]
    checks=[test(d,dims) for _ in range(3) for d,dims in cases]
    print('Separating flattenings',len(checks),'matrix entries',sum(checks),'PASS')
