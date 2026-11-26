"""Verificação independente com Fraction, sem mpmath ou float nas decisões.
Gera uma transcrição Lean dos cálculos racionais. As cotas de Taylor são
justificadas matematicamente no README; seu vínculo com Real.log/exp ainda
precisa ser formalizado em Lean.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
N=64
GRID=10**36
nodes=[]; checks=[]

def log_kernel(x):
    assert 1 <= x <= 2
    u=(x-1)/(x+1)
    s=2*sum((u**(2*j+1)/F(2*j+1) for j in range(N)), F(0))
    tail=2*u**(2*N+1)/(F(2*N+1)*(1-u*u))
    return s,s+tail

def log_bound(x):
    assert x>0
    y=x; m=0
    while y>2: y/=2; m+=1
    while y<1: y*=2; m-=1
    a,b=log_kernel(y); l,u=log_kernel(F(2))
    return a+min(m*l,m*u), b+max(m*l,m*u),m

def exp_bound(x):
    v=abs(x); m=0
    while v>1: v/=2; m+=1
    s=sum((v**j/F(factorial(j)) for j in range(N)),F(0))
    e=2*v**N/F(factorial(N))
    a,b=s**(2**m),(s+e)**(2**m)
    if x<0: a,b=1/b,1/a
    return a,b,m

def floor_grid(x): return F(x.numerator*GRID//x.denominator,GRID)
def ceil_grid(x): return -floor_grid(-x)
def lit(x): return f'({x.numerator} / {x.denominator} : ℚ)'

class I:
    def __init__(self,lo,hi=None,check=None):
        self.lo=floor_grid(F(lo)); self.hi=ceil_grid(F(lo if hi is None else hi))
        self.id=len(nodes); nodes.append(self)
        if check: checks.append(check.format(out=self.name))
    @property
    def name(self): return f'v{self.id}'
    def add(self,y):
        return I(self.lo+y.lo,self.hi+y.hi,f'addOK {self.name} {y.name} {{out}}')
    def sub(self,y):
        return I(self.lo-y.hi,self.hi-y.lo,f'subOK {self.name} {y.name} {{out}}')
    def mul(self,y):
        z=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(z),max(z),f'mulOK {self.name} {y.name} {{out}}')
    def div(self,y):
        assert y.lo>0 or y.hi<0
        z=[a/b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(z),max(z),f'divOK {self.name} {y.name} {{out}}')
    def log(self):
        a,_,m=log_bound(self.lo); _,b,n=log_bound(self.hi)
        return I(a,b,f'logOK {self.name} ({m}) ({n}) {{out}}')
    def exp(self):
        a,_,m=exp_bound(self.lo); _,b,n=exp_bound(self.hi)
        return I(a,b,f'expOK {self.name} {m} {n} {{out}}')
    def __add__(self,y): return self.add(asI(y))
    def __radd__(self,y): return asI(y).add(self)
    def __sub__(self,y): return self.sub(asI(y))
    def __rsub__(self,y): return asI(y).sub(self)
    def __mul__(self,y): return self.mul(asI(y))
    def __rmul__(self,y): return asI(y).mul(self)
    def __truediv__(self,y): return self.div(asI(y))
    def __rtruediv__(self,y): return asI(y).div(self)
    def __neg__(self): return asI(0).sub(self)

def asI(x): return x if isinstance(x,I) else I(x)
L=I(2).log(); q=L/I(3).log(); g=1/q
H=lambda t: -(t*t.log()+(1-t)*(1-t).log())/L
D=lambda w,u: w*((1+u.exp()).log()/w).exp().add(((L+u/2)/w).exp()).log()/L
Hq=H(q)
a=I('0.5763592424529269'); b=I('0.2562840419336458'); c=1-a-b
T=I('0.6309297564280254')
u1,u2,u3=map(I,['1.1305669362029025','0.8731553827678523','1.1403418392931424'])
l1,l2,l3=u1/L,u2/L,u3/L
d=((1-T)/T).log()/L; f=H(T)+d*(q-T)
A,B,C=D(a,u1),D(b,u2),D(1-a,u3)
DD=D(1-b,u1)-A
K,TT,X,Z,S=[C-q*l3+q*l2+f-q*l1,A-C+q*l3-2*q*l2-f+q*l1,l2-l3+g*(f-q*l1)-d,-2*q*l2+q*l3-f+q*l1,B-q*l2-C+q*l3]
co1=[K-DD,TT+2*DD,X-g*DD,Z+2*DD,S+DD]
co2=[K-c,TT+DD+c,X-g*c,Z+2*c,S+c]
limits1=list(map(F,['1.879645034807125422','0.000000000000000512','0','0','0.000000000000000250']))
limits2=list(map(F,['1.878031022430272481','0.001614012376853453','0','0','0.001614012376853453']))
for i,(cs,ls) in enumerate(((co1,limits1),(co2,limits2)),1):
    for v,lim in zip(cs,ls):
        assert v.hi<=lim
        checks.append(f'decide ({v.name}.hi ≤ {lit(lim)})')
    print('Caso',i,'coeficientes (intervalos racionais):')
    for v in cs: print(v.lo, v.hi)
assert Hq.lo>=F('0.949955527188330634') and Hq.hi<=F('0.949955527188330635')
checks += [f'decide ({lit(F("0.949955527188330634"))} ≤ {Hq.name}.lo)',f'decide ({Hq.name}.hi ≤ {lit(F("0.949955527188330635"))})']
upper1=(co1[0].hi+max(0,co1[1].hi)+max(0,co1[2].hi)+max(0,co1[4].hi))/2
upper2=(co2[0].hi+max(0,co2[1].hi,co2[4].hi))/2
assert max(upper1,upper2)<F('0.939822517403564')
assert Hq.lo-max(upper1,upper2)>F('.010132')
print('U1 =', upper1, '\nU2 =', upper2)
print('Economia > 0.010132, certificada com frações exatas.')
print('Nós:',len(nodes),'verificações:',len(checks))
root=Path(__file__).resolve().parent.parent
out=['import MartinsTerras.RationalChecker','namespace MartinsTerras.Numeric','open MartinsTerras.RationalChecker','']
for v in nodes: out.append(f'def {v.name} : Bounds := ⟨{lit(v.lo)}, {lit(v.hi)}⟩')
out+=['','def allChecks : List Bool := [',',\n'.join('  '+s for s in checks),']','','set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in','theorem rational_transcript : allChecks.all id = true := by','  native_decide','','end MartinsTerras.Numeric','']
(root/'MartinsTerras'/'Numeric.lean').write_text('\n'.join(out),encoding='utf-8')
