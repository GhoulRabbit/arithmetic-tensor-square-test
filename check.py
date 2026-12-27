"""Independent exact checks of the sign conventions and the two continued arms."""
from itertools import product
from fractions import Fraction as F
from math import comb
from functools import lru_cache

def zero(n):
    return [[0]*n for _ in range(n)]
def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def mul(A,B):
    C=zero(len(A))
    for i,row in enumerate(A):
        for j,x in enumerate(row):
            if x:
                for k,y in enumerate(B[j]):
                    if y:C[i][k]+=x*y
    return C
def tr(A):
    return sum(a[i] for i,a in enumerate(A))

def check_dimensions(p,q):
    # h_n(1^p;1^q), then ordinary Jacobi-Trudi by exact row operations
    def h(n):
        if n<0:return 0
        if p==0:return comb(q,n) if n<=q else 0
        return sum(comb(q,i)*comb(n-i+p-1,p-1) for i in range(min(q,n)+1))
    @lru_cache(None)
    def D(a,b):
        if a==0 or b==0:return 1
        A=[[F(h(b-i+j)) for j in range(a)] for i in range(a)]
        det=1
        for i in range(a):
            j=next((j for j in range(i,a) if A[j][i]),None)
            if j is None:return 0
            if j!=i:A[j],A[i]=A[i],A[j];det=-det
            d=A[i][i];det*=d
            for k in range(i+1,a):
                m=A[k][i]/d
                for l in range(i,a):A[k][l]-=m*A[i][l]
        assert det.denominator==1
        return int(det)
    for a,b in product(range(1,10),repeat=2):
        assert bool(D(a,b))==(a<=p or b<=q)
        assert D(a,b)**2==D(a-1,b)*D(a+1,b)+D(a,b-1)*D(a,b+1)
        if (a==p and b>=q) or (b==q and a>=p):assert D(a,b)==2**(p*q)
    return 81

def kac(p,q,c,e):
    # Negative odd matrix units in a fixed PBW order, using the supercommutator.
    fs=[(i,j) for i in range(p,p+q) for j in range(p)]
    d=p+q
    def odd(i):return int(i>=p)
    def wedge(k,w):
        if (w>>k)&1:return (0,0)
        return ((-1)**(w&((1<<k)-1)).bit_count(),w|(1<<k))
    @lru_cache(None)
    def act(i,j,w):
        if i>=p and j<p:
            s,r=wedge(fs.index((i,j)),w)
            return {r:s} if s else {}
        if not w:return {0:c if i<p else e} if i==j else {}
        k=(w&-w).bit_length()-1
        a,b=fs[k]
        power=(-1)**(odd(i)+odd(j))
        w^=1<<k
        ans={}
        def add(r,x):
            if x:ans[r]=ans.get(r,0)+x
        if j==a:
            for r,x in act(i,b,w).items():add(r,x)
        if i==b:
            for r,x in act(a,j,w).items():add(r,-power*x)
        for r,x in act(i,j,w).items():
            s,v=wedge(k,r)
            add(v,power*s*x)
        return ans
    N=1<<(p*q)
    E={}
    for i,j in product(range(d),repeat=2):
        A=zero(N)
        for k in range(N):
            for r,x in act(i,j,k).items():A[r][k]=x
        E[i,j]=A
    for i,j,k,l in product(range(d),repeat=4):
        s=(-1)**((odd(i)+odd(j))*(odd(k)+odd(l)))
        A=mul(E[i,j],E[k,l]);B=mul(E[k,l],E[i,j])
        for a,b in product(range(N),repeat=2):
            assert A[a][b]-s*B[a][b]==int(j==k)*E[i,l][a][b]-s*int(i==l)*E[k,j][a][b]
    return E
@lru_cache(None)
def partial(p,q,c,e,k,h):
    # Multiply each L by 2k+1, using u=1/2. Each side has the same denominators.
    E=kac(p,q,c,e)
    N=1<<(p*q);d=p+q
    B={}
    for i,j in product(range(d),repeat=2):
        B[i,j]=[[((-1)**(int(j>=p)*y.bit_count()))*
                  ((2*k+1)*int(i==j and x==y)+2*(-1)**int(i>=p)*E[i,j][x][y])
                 for y in range(N)] for x in range(N)]
    def word(I,J):
        M=identity(N)
        for i,j in zip(I,J):M=mul(M,B[i,j])
        return tr(M)
    words=list(product(range(d),repeat=h))
    return [[word(I,J) for J in words] for I in words]
def arms(p,q,h):
    count=0
    k=-2
    for t in [-4,-2,-1,0,1,2,4]:
        for horiz in [True,False]:
            def T(i,j):
                c,e=(q+i,0) if horiz else (q,i)
                return partial(p,q,c,e,j,h)
            o=1 if horiz else -1
            L=mul(T(t,k),T(t,k+1))
            R=mul(T(t+o,k),T(t-o,k+1))
            assert L==R,(p,q,h,t,horiz)
            count+=len(L)**2
    return count

def boundary():
    d=3
    p=2
    D=[[F(1),F(3),F(5)],[F(1,3),F(1),F(7)],[F(1,5),F(1,7),F(-1)]]
    def S(i,j):
        return -1 if i>=p and j>=p else 1
    @lru_cache(None)
    def gauge(w):
        x=1
        for i in range(len(w)):
            for j in range(i+1,len(w)):
                if w[i]>w[j]:x*=S(w[i],w[j])/D[w[j]][w[i]]
        return x
    def network(word,B):
        path={word:1}
        # Two horizontal registers and three vertical ones
        for j in range(3):
            for i in [1,0]:
                a=i+j
                out={}
                for w,x in path.items():
                    y,z=w[a:a+2]
                    u=w[:a]+(z,y)+w[a+2:]
                    out[u]=out.get(u,0)+x*B(y,z)
                    out[w]=out.get(w,0)+x*F(2,2*i+4*j+1)
                path=out
        return path
    for w in product(range(d),repeat=5):
        L=network(w,lambda i,j:D[i][j]);R=network(w,S)
        assert {u:gauge(u)*x for u,x in L.items()}=={u:gauge(w)*x for u,x in R.items()}
    return d**5
if __name__=='__main__':
    print('Rectangular dimension identities:',sum(check_dimensions(p,q) for p,q in product(range(5),repeat=2) if p+q>=2))
    print('Continued arm trace entries:',sum(arms(p,q,h) for p,q in [(1,1),(1,2),(2,1)] for h in [1,2,3]))
    print('Two by three grid boundary input words:',boundary())
