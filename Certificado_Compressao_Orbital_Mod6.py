"""Compressao orbital modulo 6. Hipotese externa: verificacao de Barina <2**71.
Todas as contas do certificado sao inteiras/racionais; os floats so exibem resultados.
Aplica-se ao sufixo coprimo com 3 de uma orbita injetiva ou ciclo nao trivial.
"""
from fractions import Fraction as F
L=71; K=600; B=1<<L
P=[3**m for m in range(K+1)]
ell=[(2*p-1).bit_length() for p in P]
N=[0]*K; O=[0]*K; E=[0]*K
U=[0]*(K+1); UO=U.copy(); UE=U.copy()
partial=F(1,B) # eventual primeiro impar anterior ao sufixo

def cap6(lo,hi,t):
    if hi<=lo:return 0
    return sum((hi-1-r)//6-(lo-1-r)//6 for r in ((1,5) if t else (2,4)))

def cut(b,h,k,acc):
    tail=sum(b); best=tail
    for m,z in enumerate(b):
        tail-=z; e=ell[m]+k-h
        if e<=k:best=min(best,acc[e]+tail)
    return best

for k in range(L,K):
    dp=[1]; op=[0]; bestN=bestO=bestE=1<<k
    for h in range(1,k+1):
        d2=[0]*(h+1); o2=[0]*(h+1)
        for m in range(h+1):
            if (P[m]<<(k-h+1))<=B:continue
            d2[m]=(dp[m] if m<h else 0)+(dp[m-1] if m else 0)
            o2[m]=((op[m] if m<h else 0)+(op[m-1] if m else 0)) if h>1 else int(m==1)
        dp,op=d2,o2
        if h<(k//2 if k<=180 else k-3):continue
        scale=1<<(k-h); bb=[[],[],[]]; bp=[[[],[],[]],[[],[],[]]]
        for m in range(h+1):
            lo=max(P[m]*scale,B); hi=2*P[m]*scale
            caps=[cap6(lo,hi,t) for t in (0,1)]
            if hi>lo and (hi-1).bit_length()-1<k:
                l=lo.bit_length()-1; u=(hi-1).bit_length()-1
                caps=[min(caps[0],UE[u+1]-UE[l]),min(caps[1],UO[u+1]-UO[l])]
                total=min(sum(caps),U[u+1]-U[l])
            else:total=sum(caps)
            words=[dp[m],op[m],dp[m]-op[m]]
            if h<k:
                n=scale//2; nn=(2*n+2)//3
                for t in (0,1):
                    c=caps[t] if (P[m+t]<<(k-h))>B else 0
                    for typ,w in enumerate(words):bp[t][typ].append(min(c,w*nn))
                for typ in range(3):bb[typ].append(min(total,bp[0][typ][-1]+bp[1][typ][-1]))
            else:
                for typ,w in enumerate(words):bb[typ].append(min(total,w))
        v=[cut(b,h,k,U) for b in bb]
        if h<k:
            for typ in range(3):v[typ]=min(v[typ],cut(bp[0][typ],h,k,UE)+cut(bp[1][typ],h,k,UO))
        bestN=min(bestN,v[0]); bestO=min(bestO,v[1]); bestE=min(bestE,v[2])
    O[k]=min(bestO,bestN); E[k]=min(bestE,bestN,N[k-1]); N[k]=min(bestN,O[k]+E[k]); O[k]=min(O[k],N[k]); E[k]=min(E[k],N[k]);
    U[k+1]=U[k]+N[k]; UO[k+1]=UO[k]+O[k]; UE[k+1]=UE[k]+E[k]
    partial+=F(O[k],1<<k)
    if k in (71,73,80,100,180,200,300,500,599):print(k,float(partial),float(F(O[k],1<<k)),flush=True)
r=F(97,50)
assert 3**5<2**8
assert all(2*3**(5*k//8)<=2**(k-2) for k in range(K,K+8))
assert r**8>F(8**8,5**5*3**3)
assert 3*(r-1-1/r)>1
assert all(U[k]<=3*r**k for k in (K-1,K))
tail=3*r*(r/2)**K/(1-r/2)
print('final',float(partial),float(tail),float(partial+tail),flush=True)
assert partial+tail < F(605370,10**6)
assert F(605370,3*10**6)<F(18,89) # ln(49/40)>2*(49-40)/(49+40)
print('CERTIFICADO: R < 0.605370 e P < 49/40.',flush=True)
