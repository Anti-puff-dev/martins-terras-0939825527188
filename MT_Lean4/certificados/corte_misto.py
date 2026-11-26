"""Certificado intervalar da transferencia escalar Martins–Terras.
Corte pelo minimo futuro + congruencias mistas. Nao formaliza os lemas analiticos.
Requer mpmath. Constantes decimais fixadas; nenhuma otimizacao numerica na prova.
"""
from mpmath import iv
iv.dps = 60
I = iv.mpf
L = iv.ln(I(2)); q = L/iv.ln(I(3)); g = 1/q
H = lambda t: -(t*iv.ln(t)+(1-t)*iv.ln(1-t))/L
Hq = H(q)
# B <= beta*f - d*x, tangent to binary entropy at t.
# F(w,u) is the intercept in J_w(tau) <= F(w,u) - (u/log(2))*tau.
F = lambda w,u: w*iv.ln(iv.exp(iv.ln(1+iv.exp(u))/w)+iv.exp((L+u/2)/w))/L

def base(A,B,C,t,u1,u2,u3):
    l1,l2,l3 = u1/L,u2/L,u3/L
    d = iv.ln((1-t)/t)/L
    f = H(t)+d*(q-t)
    return [C-q*l3+q*l2+f-q*l1,
            A-C+q*l3-2*q*l2-f+q*l1,
            l2-l3+g*(f-q*l1)-d,
            -2*q*l2+q*l3-f+q*l1,
            B-q*l2-C+q*l3]

def pos(u): return max(I(0),u.b)

a = I('0.5763592424529269')
b = I('0.2562840419336458')
c = 1-a-b
t = I('0.6309297564280254')
u1,u2,u3 = map(I,['1.1305669362029025','0.8731553827678523','1.1403418392931424'])
assert a.a>0 and b.a>0 and c.a>0 and t.a>I('.5') and t.b<1
A,B,C = F(a,u1),F(b,u2),F(1-a,u3)
D = F(1-b,u1)-A
K,T,X,Z,S = base(A,B,C,t,u1,u2,u3)
# d0 = g*n_B/k = 2theta + sigma - 1 - gx + 2z >=0 in limiting sectors.
# Case I d0 <= theta: prefix length d0; no mixed separation cost.
co1 = [K-D,T+2*D,X-g*D,Z+2*D,S+D]
assert co1[3].b<0
U1 = (co1[0]+pos(co1[1])+pos(co1[2])+pos(co1[4]))/2
# Case II d0 >= theta: prefix length theta; mixed cost d0-theta.
# theta+sigma<=1, x,z>=0; hence max(theta_coef,sigma_coef,0) bounds their sum.
co2 = [K-c,T+D+c,X-g*c,Z+2*c,S+c]
assert co2[2].b<0 and co2[3].b<0
U2 = (co2[0]+max(I(0),co2[1].b,co2[4].b))/2
U = max(U1.b,U2.b)
# Entropy truncation: sectors with W > H-.010132 force x < .014;
# z <= gx, theta <= (1+gx-z)/2, so beta-gx=1-theta-z > .46.
internal=I('.010132'); final=I('.01013'); lam=iv.ln(q/(1-q))/L
assert (internal/lam).b<I('.014')
assert (1-(1+g*I('.014'))/2-g*I('.014')).a>I('.46')
assert U < (Hq-internal).a
for name,value in [('q',q),('H',Hq),('a',a),('b',b),('c',c),('case I coefficients',co1),('case II coefficients',co2),('case I upper',U1),('case II upper',U2),('upper',U),('economy',Hq-U),('candidate exponent',Hq-final)]:
    print(name, value)
print('CERTIFIED scalar economy > .010132; candidate final .01013')
# Independent refinement of the nearby-D contribution, using the fixed-D penalty.
a=I('.4182306991535273');b=I('.22345574088771897');c=1-a-b;t=I('.6183595548321864')
u1,u2,u3=map(I,['1.1367164293702583','0.7177841184909349','1.1078245922249836'])
K,T,X,Z,S=base(F(a,u1),F(b,u2),F(b,u3),t,u1,u2,u3)
assert c.a>0 and Z.b<0
near=(K+c*I('.485')+pos(T)+pos(X)+pos(S))/2
assert near.b<(Hq-I('.01002')).a
print('Nearby D threshold .485 upper',near)
print('DONE')
