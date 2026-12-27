"""Independent finite-field checks of the Hecke crossing formulas.
All numerical equalities use integers modulo a prime. This is a check of
identities, not a substitute for two-adic continuation or the preflat argument.
"""
from functools import lru_cache
from itertools import product
import numpy as np
P=10007
v=3
gamma=(v-pow(v,-1,P))%P
ident=lambda n: np.eye(n,dtype=np.int64)
def inv(M):
    n=len(M); assert M.shape==(n,n)
    A=np.concatenate((M%P,ident(n)),axis=1)
    for j in range(n):
        rr=np.flatnonzero(A[j:,j]); assert len(rr),'singular test matrix'
        i=int(rr[0])+j
        A[[j,i]]=A[[i,j]]
        A[j]=A[j]*pow(int(A[j,j]),-1,P)%P
        col=A[:,j].copy();col[j]=0
        A=(A-col[:,None]*A[j])%P
    return A[:,n:]
def piv(M):
    A=M.copy()%P; k=0; cols=[]
    for j in range(A.shape[1]):
        rr=np.flatnonzero(A[k:,j])
        if not len(rr):continue
        i=k+int(rr[0])
        A[[k,i]]=A[[i,k]]
        A[k]=A[k]*pow(int(A[k,j]),-1,P)%P
        col=A[:,j].copy();col[k]=0
        A=(A-col[:,None]*A[k])%P
        k+=1;cols.append(j)
        if k==len(A):break
    return cols
def c(z):
    z=z%P
    return gamma*z*pow(1-z,-1,P)%P
def bmodel(p,q):
    d=p+q
    M=np.zeros((d*d,d*d),dtype=np.int64)
    for i,j in product(range(d),repeat=2):
        if i==j:
            M[i*d+i,i*d+i]=v if i<p else -pow(v,-1,P)
        else:
            M[j*d+i,i*d+j]=1
            if i>j:M[i*d+j,i*d+j]=gamma
    return M%P
def apply(M,F,k,n,d):
    r=F.shape[1]
    A=F.reshape((d**k,d*d,d**(n-2-k)*r))
    return ((M@A)%P).reshape(-1,r)
def shape_cells(lam):
    return tuple((i,j) for i,b in enumerate(lam) for j in range(b))
def addable(lam):
    return [j-i for i,j in enumerate((*lam,0)) if i==0 or lam[i-1]>j]
@lru_cache(None)
def maps(p,q,lam):
    if not lam:return ident(1),ident(1)
    d=p+q; n=sum(lam)
    old=(*lam[:-1],lam[-1]-1) if lam[-1]>1 else lam[:-1]
    U0,R0=maps(p,q,old)
    U=np.kron(U0,ident(d)); R=np.kron(R0,ident(d))
    if U.shape[1]==0:return U,R
    M=bmodel(p,q)
    W=U
    for k in [*range(n-2,-1,-1),*range(n-1)]:
        W=apply(M,W,k,n,d)
    J=R@W%P
    assert np.array_equal(U@J%P,W)
    e=lam[-1]-len(lam)
    target=pow(v,2*e,P)
    Id=ident(len(J));Q=Id
    for a in addable(old):
        if a==e:continue
        x=pow(v,2*a,P)
        Q=Q@((J-x*Id)%P)%P*pow(target-x,-1,P)%P
    assert np.array_equal(Q@Q%P,Q)
    L=Q[:,piv(Q)]
    rows=piv(L.T)
    Rt=inv(L[rows])@Q[rows]%P if rows else np.zeros((0,len(J)),dtype=np.int64)
    assert np.array_equal(L@Rt%P,Q)
    return U@L%P,Rt@R%P
@lru_cache(None)
def crossing(p,q,a,b,k,base):
    d=p+q
    if a*b==0:return ident(d)
    lam=(b,)*a
    U,R=maps(p,q,lam)
    if not U.shape[1]:return np.zeros((0,0),dtype=np.int64)
    X=np.kron(U,ident(d))
    n=a*b
    M=bmodel(p,q)
    cells=shape_cells(lam)
    for pos in range(n-1,-1,-1):
        i,j=cells[pos]
        z=base*pow(v,2*(k+j-i),P)%P
        X=apply((M+c(z)*ident(d*d))%P,X,pos,n+1,d)
    r=U.shape[1]
    X=(np.kron(ident(d),R)@X%P).reshape(d,r,r,d)
    return X.transpose(1,0,2,3).reshape(r*d,r*d)
@lru_cache(None)
def tr(p,q,a,b,k,base,g,l):
    d=p+q
    if not a*b:return ident(d**l)
    X=crossing(p,q,a,b,k,base)
    if not X.size:return ident(d**l)*0
    r=len(X)//d
    U,R=maps(p,q,(b,)*a)
    weights=np.array([1],dtype=np.int64)
    for _ in range(a*b):
        weights=np.kron(weights,g)%P
    G=R@(weights[:,None]*U%P)%P
    # first two indices are output and input of the grouped vertical space
    L=X.reshape(r,d,r,d).transpose(1,3,0,2)
    T=ident(r).reshape(1,1,r,r)
    for j in range(l):
        T=(T[:,None,:,None]@L[None,:,None,:]%P).reshape(d**(j+1),d**(j+1),r,r)
    return np.trace(G@T%P,axis1=2,axis2=3)%P
def test_t(p,q,a,b,k,base,g,l):
    A=lambda x,y,z:tr(p,q,x,y,z,base,g,l)
    lhs=A(a,b,k)@A(a,b,k+1)%P
    rhs=(A(a,b+1,k)@A(a,b-1,k+1)+A(a-1,b,k)@A(a+1,b,k+1))%P
    assert np.array_equal(lhs,rhs),(p,q,a,b,k,base,l)
    assert np.array_equal(lhs,A(a,b,k+1)@A(a,b,k)%P)
    return lhs.size
def ext(p,q,delta,k,s,base,g,l):
    h=delta==1
    w=1
    for x in (g[:p] if h else g[p:]):w=w*x%P
    @lru_cache(None)
    def A(t,k):
        if t>=0:
            return tr(p,q,p if h else p+t,q+t if h else q,k,base,g,l)*pow(w,-t,P)%P
        K=k-delta
        return (inv(A(t+2,K))@A(t+1,K)%P)@A(t+1,k)%P
    return A(-s,k)
def main():
    nt=na=nb=0
    for p,q in [(1,1),(1,2),(2,1),(3,0),(0,3)]:
        d=p+q
        B=bmodel(p,q)
        assert np.array_equal(B@B%P,(ident(d*d)+gamma*B)%P)
        A=np.kron(B,ident(d));C=np.kron(ident(d),B)
        assert np.array_equal(A@C@A%P,C@A@C%P)
        nb+=B.size+A.size
        for a,b in [(1,1),(1,2),(2,1),(2,2),(1,3),(3,1)]:
            if a>p and b>q:continue
            for k,g,l in [(-1,tuple(range(3,3+d)),1),(0,(1,)*d,2),(1,tuple(range(7,7+d)),3)]:
                nt+=test_t(p,q,a,b,k,17,g,l)
        if p*q:
            for delta,s,l in product((1,-1),(1,2,3),(1,2)):
                mats=[]
                for t in range(p*q+4):
                    g=tuple(7+3*j+(2+j*j)*t for j in range(d))
                    mats.append(ext(p,q,delta,1,s,17,g,l))
                for _ in range(p*q+1):
                    mats=[(b-a)%P for a,b in zip(mats,mats[1:])]
                for M in mats:
                    assert not np.any(M),(p,q,delta,s,l)
                    na+=M.size
    print('Hecke relation and braid entries',nb)
    print('weighted T identities and commuting matrix entries',nt,nt)
    print('negative arm finite differences beyond degree pq',na)
    print('PASS')
if __name__=='__main__':main()