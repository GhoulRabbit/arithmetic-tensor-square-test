"""Check the additive and multiplicative local interchange relations."""
from itertools import combinations,combinations_with_replacement
from math import sqrt,log
import numpy as np
p=10007
def inv(x):return pow(int(x),-1,p)
def I(n):return np.eye(n,dtype=np.int64)
def flip(d):return I(d*d).reshape(d,d,d,d).transpose(1,0,2,3).reshape(d*d,d*d)
def check(d,m,B,L,x,y,k):
    R=np.kron(B+k*I(d*d)%p,I(m))%p
    def prod(a,b):
        A=np.kron(I(d),L(a)).reshape(d,d,m,d,d,m)
        A=A.transpose(1,0,2,4,3,5).reshape(d*d*m,-1)
        return A@np.kron(I(d),L(b))%p
    assert np.array_equal(prod(x,y)@R%p,R@prod(y,x)%p)
    return R.size
def additive(d,n,alt):
    basis=list((combinations if alt else combinations_with_replacement)(range(d),n))
    m=len(basis)
    A=np.zeros((d,m,d,m),dtype=np.int64)
    for col,v in enumerate(basis):
        for k,i in enumerate(v):
            for j in range(d):
                w=v[:k]+(j,)+v[k+1:]
                if alt and len(set(w))<n:continue
                sign=(-1)**sum(x>y for a,x in enumerate(w) for y in w[a+1:]) if alt else 1
                A[i,basis.index(tuple(sorted(w))),j,col]+=sign
    A=A.reshape(d*m,d*m)
    x,y=3*inv(2)%p,7*inv(2)%p
    return check(d,m,flip(d),lambda z:(I(d*m)-inv(z)*A)%p,x,y,inv(x-y))
def multiplicative(d,e,v):
    g=(v-inv(v))%p
    B=flip(d)
    for i in range(d):
        for j in range(d):
            if i==j:B[i*d+j,i*d+j]=v if i<e else -inv(v)
            elif i>j:B[i*d+j,i*d+j]=g
    L=lambda z:flip(d)@(B+g*z*inv(1-z)%p*I(d*d))%p
    x,y=2,5
    return check(d,d,B,L,x,y,g*y*inv(x-y)%p)
if __name__=='__main__':
    print('Additive RLL entries',sum(additive(d,n,alt) for d in range(2,5)
          for n in range(1,3) for alt in (True,False)),'PASS')
    print('Multiplicative RLL entries',sum(multiplicative(d,e,v) for d in range(2,5)
          for e in range(d+1) for v in (-3,3)),'PASS')
    for d in (2,3,4,8,16,64):
        a=2/(d*(d+sqrt(d*d-4)))
        u=1-a
        previous=2*(a+sqrt(1+u*u))
        current=2*(a+u*log(2,d)+sqrt(1+(u*log(d/2,d))**2))
        assert (current-previous)*log(d,2)>2-sqrt(2)
        print('Alphabet %s, coefficients %.8f and %.8f'%(d,previous,current))
