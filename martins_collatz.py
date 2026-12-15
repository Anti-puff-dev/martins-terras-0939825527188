from fractions import Fraction
from itertools import product

def C(n):
    return n//2 if n%2==0 else 3*n+1

def check(a,L):
    if a<1 or L<0: raise ValueError('a >= 1, L >= 0')

def sobrevivencia(a,L):
    check(a,L); n=a; s=1; total=0
    for k in range(L):
        s *= 1-1//n
        total += s
        n=C(n)
    return total

def absorcao(a,L):
    check(a,L); n=a; total=0
    for k in range(L):
        total += 1-1//n
        n=C(n)-3*(1//n)
    return total

def H(a,k):
    for bits in product((0,1),repeat=k):
        N,d= a,1
        for b in bits:
            if (N-d*b)%(2*d): break
            N=6**b*N+2*b*d; d*=2
        else:
            if N==d: return 1
    return 0

def paridades(a,L):
    check(a,L); s=1; total=0
    for k in range(L):
        s *= 1-H(a,k); total += s
        if not s: break
    return total

def geradora(a,L,z):
    check(a,L); z=Fraction(z)
    if not 0<=z<1: raise ValueError('0 <= z < 1')
    n=a; g=Fraction(0); w=Fraction(1)
    for k in range(L):
        if n==1: break
        g+=w; w*=z; n=C(n)
    return g

def transferencia(a,L,z):
    z=Fraction(z)
    return (1-z)*geradora(a,L,z)

def tempo(a,L):
    t=absorcao(a,L)
    if t<L: return t
    n=a
    for _ in range(L): n=C(n)-3*(1//n)
    return L if n==1 else None

if __name__=='__main__':
    for a in range(1,21):
        for L in range(9):
            t=sobrevivencia(a,L)
            assert t==absorcao(a,L)==paridades(a,L)
            z=Fraction(2,3)
            assert geradora(a,L,z)==(1-z**t)/(1-z)
    for a in (1,2,3,7,27,97,263,541,7919):
        print(a,tempo(a,10000))
