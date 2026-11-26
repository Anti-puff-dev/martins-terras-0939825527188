"""Certificado racional do operador e verificação intervalar das cotas."""
from fractions import Fraction as F
from mpmath import iv
z = F(3, 5)
f = {1: z, 2: F(1)}
for b in range(1, 5):
    Q, P = 3**(b+1), 2*3**b
    w = [z**j for j in range(P)]
    t2 = [pow(2, a, Q) for a in range(1, P+1)]
    nxt = {}
    for c in range(1, Q):
        if c % 3 == 0:
            continue
        total = F(0)
        for j in range(P):
            t = t2[j]*c % Q
            if t % 3 == 1 and t % 9 != 1:
                total += w[j]*f[(t-1)//3]
        nxt[c] = total/(1-z**P)
    lam, cmax = max((v/(z if c%3 == 1 else 1), c)
                    for c,v in nxt.items())
    print(b, 'modulo', Q, 'maximizador', cmax, 'Lambda', float(lam))
    f = nxt
assert lam < F(2653, 2000)
iv.dps = 50
I = iv.mpf
q = iv.log(2)/iv.log(3)
g = 1/q
L2 = iv.log(2)
H = -(q*iv.log(q)+(1-q)*iv.log(1-q))/L2
slope = iv.log(q/(1-q))/L2
A = iv.log(I(5)/3)/L2
C = iv.log(I(2653)/2000)/(4*L2)
th = I('0.45')
beta = 1-th + I('0.014')*g
Fmax = (1-th-q*th)*A+q*th*C
assert slope*I('0.014') > I('0.01')
assert 2*q*q*I('0.1')**2/(I('0.55')*L2) > I('0.01')
assert (1+I('0.014')*g)/2 < I('0.52')
assert q/(1+q) > I('0.38')
assert 1/(1+q) < I('0.62')
assert -A-q*A+q*C < 0
assert H < I('0.949955528')
assert beta < I('0.572190')
assert Fmax < I('0.225027')
upper = (I('0.949955528')+I('0.572190')+I('0.225027')+I('0.13'))/2
assert upper == I('0.938586264') or (upper < I('0.938586265') and upper > I('0.938586263'))
assert upper < H-I('0.01')
print('H:', H, '\nbeta_max:', beta, '\nf ponderado max:', Fmax)
print('Cota sem arredondamentos:', (H+beta+Fmax+I('0.13'))/2)
print('Cota conservadora:',upper, '\nMargem:',H-I('0.01')-upper)
print('Certificado concluido.')
