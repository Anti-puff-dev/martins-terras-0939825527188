"""Same common-denominator recursion as Circular.lean."""
N=[0,3,5]; D=5
for b in range(1,5):
    Q=3**(b+1); P=2*3**b
    w=[3**j*5**(P-j) for j in range(P)]
    nxt=[]
    for c in range(Q):
        total=0
        if c%3:
            for j in range(P):
                t=pow(2,j+1,Q)*c%Q
                if t%3==1 and t%9!=1: total+=w[j]*N[(t-1)//3]
        nxt.append(total)
    N=nxt; D*=5**P-3**P
assert all(c%3==0 or 2000*5*N[c]<2653*D*(3 if c%3==1 else 5) for c in range(243))
print('PASS: 162 unidades módulo 243; Lambda_4(3/5) < 2653/2000.')
