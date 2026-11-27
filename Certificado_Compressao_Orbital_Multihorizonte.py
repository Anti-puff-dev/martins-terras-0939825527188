"""Limite harmonico orbital por aritmetica inteira e racional.
Hipotese externa: convergencia de todos os inteiros abaixo de 2**71.
DP de prefixos; todos os horizontes k//2..k ate k=180, depois h=k.
Nao verifica Collatz nem a verificacao de Barina.
"""
from fractions import Fraction as F
L=71; K=600
P=[3**m for m in range(K+1)]
ell=[(2*p-1).bit_length() for p in P]
U=[0]*(K+1); N=[0]*K; O=[0]*K
partial=F(0)
for k in range(L,K):
    # every prefix j must permit endpoint >=2^L; upper endpoint strictly below 2^(k-j+1)*3^m
    # threshold m minimal with (3^m << (k-j+1)) > 2^L
    dp=[1]; op=[0]
    for j in range(1,k+1):
        dp2=[0]*(j+1); op2=[0]*(j+1)
        for m in range(j+1):
            if (P[m] << (k-j+1)) <= (1<<L):continue
            dp2[m]=(dp[m] if m<j else 0)+(dp[m-1] if m else 0)
            op2[m]=(op[m] if m<j else 0)+(op[m-1] if m else 0) if j>1 else int(m==1)
        dp,op=dp2,op2
        if j!=k and (k>180 or j<k//2):continue
        b=[]; o=[]; scale=1<<(k-j)
        for m in range(j+1):
            lo=max(P[m]*scale,1<<L); hi=2*P[m]*scale
            cap=max(0,(hi-lo)-((hi-1)//3-(lo-1)//3)) if m else max(0,hi-lo)
            # Restrict each destination sector using known shell bounds, when wholly below the current shell.
            lo_shell=lo.bit_length()-1; hi_shell=(hi-1).bit_length()-1
            if hi_shell<k and hi>lo: cap=min(cap,sum(N[lo_shell:hi_shell+1]))
            b.append(min(dp[m]*scale,cap)); o.append(min(op[m]*scale,cap))
        def bound(b):
            tail=sum(b); best=tail
            for m in range(j+1):
                tail-=b[m]
                e=ell[m]+k-j
                if e<=k:best=min(best,U[e]+tail)
            return best
        bj,oj=bound(b),bound(o)
        if j==max(1,k//2) or (k>180 and j==k): bestN,bestO=bj,oj
        else: bestN,bestO=min(bestN,bj),min(bestO,oj)
    O[k]=bestO; N[k]=min(bestN,O[k]+N[k-1]); U[k+1]=U[k]+N[k]
    partial+=F(O[k],2**k)
    if k in [71,72,73,80,100,200,300,500,599]:print(k,float(partial),float(F(N[k],2**k)),flush=True)
r=F(97,50)
# Cauda: para k >= 600, 2*3^floor(5k/8) <= 2^(k-2).
assert 3**5 < 2**8
assert all(2*3**(5*k//8)<=2**(k-2) for k in range(K,K+8))
# Majorante de Chernoff para o peso >= 5k/8.
assert r**8 > F(8**8,5**5*3**3)
# Super-solucao da recorrencia U[k+1] <= U[k]+U[k-1]+r**k.
assert 3*(r-1-1/r)>1
assert all(U[k]<=3*r**k for k in [K-1,K])
tail=3*r*(r/2)**K/(1-r/2)
print('final',float(partial),float(tail),float(partial+tail))

assert partial+tail < F(744658146,10**9)
assert partial+tail < F(745,1000)
# log(9/7) > 1/4 > 0.745/3.
assert F(745,3000)<F(1,4)
print('CERTIFICADO: R < 0.744658146 < 0.745; P < 9/7.')
