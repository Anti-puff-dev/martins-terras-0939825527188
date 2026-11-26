"""Certificado escalar do corte pelo minimo da altura multiplicativa.
Todas as constantes escolhidas abaixo sao decimais racionais. A otimizacao
numerica NAO faz parte da prova. Os lemas analiticos nao sao formalizados aqui.
"""
from mpmath import iv
iv.dps=60
I=iv.mpf
L=iv.ln(I(2)); q=L/iv.ln(I(3)); g=1/q
w=I('0.6384838252715676'); t=I('0.6197038046037207')
u1=I('1.1623747271741935231915115864345846')
u2=I('0.7895469145971196915662279155046224')
u3=I('1.1595216492167837890690247945515990')
H=lambda t: -(t*iv.ln(t)+(1-t)*iv.ln(1-t))/L
F=lambda w,u: w*iv.ln(iv.exp(iv.ln(1+iv.exp(u))/w)+iv.exp((L+u/2)/w))/L
l1,l2,l3=u1/L,u2/L,u3/L
F1,F2,F3=F(w,u1),F(1-w,u2),F(1-w,u3)
d=iv.ln((1-t)/t)/L; f=H(t)+d*(q-t)
C=F3-q*l3+q*l2+f-q*l1
cth=F1-F3+q*l3-2*q*l2-f+q*l1
cx=l2-l3+g*(f-q*l1)-d
cz=-2*q*l2+q*l3-f+q*l1
ca=F2-q*l2-F3+q*l3
# On limiting sectors: theta,a,x in [0,1], z>=0. No grid required.
assert cz.b<0 and t.a>I('.5') and t.b<1 and w.a>0 and w.b<1
U=(C+max(I(0),cth.b)+max(I(0),cx.b)+max(I(0),ca.b))/2
Hq=H(q); economy=Hq-U
assert economy.a>I('0.0094357')
for name,value in [('q',q),('H',Hq),('C',C),('c_theta',cth),('c_x',cx),('c_z',cz),('c_a',ca),('U',U),('economy',economy)]:
    print(name,value)
print('CERTIFIED scalar economy > 0.0094357')
print('candidate final economy 0.009435 (reserve > 0.0000007)')
print('candidate exponent',Hq-I('0.009435'))
# Optional setorial refinements for the target economy .01 (internal .01002).
G=Hq-I('.01002')
valley_bound=U+cz.b*I('.0043')/2
assert valley_bound.b<G.a
# If W>G, entropy tangent forces x < .014. Limiting beta >= .5.
assert (I('.01002')/(iv.ln(q/(1-q))/L)).b<I('.014')
assert (q-I('.028')).a>I('.60') and q.b<I('.64')
z4=lambda t:(1-t)**4+4*t*(1-t)**3+t**4
zmin=z4((3-iv.sqrt(I(3)))/2); zmax=max(z4(I('.60')).b,z4(I('.64')).b)
KL=lambda r,z:(r*iv.ln(r/z)+(1-r)*iv.ln((1-r)/(1-z)))/L
low=KL(I('.25'),zmin.a)/16
high=KL(I('.365'),zmax)/16
assert (U-low).b<G.a and (U-high).b<G.a
for name,value in [('valley_bound_z_ge_.0043',valley_bound),('z4_min',zmin),('z4_max',zmax),('low_tail_saving',low),('high_tail_saving',high),('low_tail_bound',U-low),('high_tail_bound',U-high)]:print(name,value)
print('CERTIFIED setorial transfer for final .01: z>=.0043 or rho4<=.25 or rho4>=.365')
