"""Stand-alone equilibrium checks under iid states throughout permanent exclusion."""
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt

beta, delta = F(1,2), F(4,5)
D = (28,32)
assert all(flow+beta*sum(D)/2 == d for flow,d in zip([13,17],D))
cost=F(33,200)
ex=F(15,2)
h=F(2,41)
grid=[i*h for i in range(206)]
pm=[F(1,410)]*205+[F(1,2)]
def E(f):
    return sum(p*f(i) for i,p in enumerate(pm))
ez=E(lambda i:grid[i])
loss=2*(ex-ez)
assert loss==F(1,41)
def values(a,z):
    return tuple(max(d,32+a-z) for d in D)
def repay(a,z):
    return F(sum(32+a-z>=d for d in D),2)
def clip(i):
    return min(205,max(-1,i))
def candidate(k,m):
    p=E(lambda i:(i<=k)+(i<=m))
    intercept=20-cost+15-32-loss+E(lambda i:F(3,20)*grid[i]*((i<=k)+(i<=m))+(i<=m))
    return intercept/(1-p/4)
# a = A-32. Enumerate possible index pairs including empty/full repayment sets.
results=[]
for base in range(-83,206):
    k,m=clip(base),clip(base+82)
    a=candidate(k,m)
    if (clip(a//h),clip((a+4)//h))!=(k,m):
        continue
    r=[repay(a,z) for z in grid]
    ev=[sum(values(a,z))/F(2) for z in grid]
    qty=[sum(pm[j:]) for j in range(1,206)]
    q=[delta*sum(pm[i]*r[i] for i in range(j,206))/qty[j-1] for j in range(1,206)]
    R=[F(0)]+list(accumulate(h*v for v in q))
    assert all(0<=v<=delta for v in q)
    assert E(lambda i:R[i])==delta*E(lambda i:grid[i]*r[i])
    # On [z_i,z_{i+1}) feasible payoff differences are constant.
    # Compare infeasible choices at right-hand limit, where feasible utility is lowest.
    payoff=[R[i]+beta*ev[i] for i in range(206)]
    for i,z in enumerate(grid):
        right=grid[min(i+1,205)]
        for j,w in enumerate(grid):
            if j!=i:
                assert payoff[i]+2*(z-right)>payoff[j]+(2*(w-right) if j<i else -100)
    assert 32+a==20-cost-loss+E(lambda i:payoff[i])
    risk=1-E(lambda i:r[i])
    print('k,m',k,m,'a',a,float(a),'risk',risk,'min cutoff distance',float(min(abs(a+b-z) for b in [0,4] for z in grid)))
    results.append(risk)
assert results==[F(283,410),F(141,205),F(247,820),F(3,10),F(0)]

# Continuous residuals as coefficients of a^0,a^1,a^2. E X =7.5.
# For each c in {0,4}, add .15 E[X 1{X<=a+c}]+.25(a+c)P(X<=a+c).
def coefficients(regimes):
    f=[20-cost+15-32,F(-1),F(0)]
    for c,region in zip([0,4],regimes):
        if region=='part':
            for j,v in enumerate([c*c,2*c,1]):
                f[j]+=F(13,800)*v
        elif region=='all':
            f[0]+=F(3,20)*ex+F(c,4)
            f[1]+=F(1,4)
        else:
            assert region=='none'
    return f
def residual(f,a):
    return f[0]+a*(f[1]+a*f[2])
f=coefficients(['part','part'])
assert [400*v for v in f]==[1238,-348,13]
assert 174**2-13*1238==14182
assert 119**2<14182<120**2
assert 0<F(174-120,13)<F(174-119,13)<6
print('continuum low a=(174-sqrt(14182))/13, risk=(18-a)/20',float((18-(174-14182**.5)/13)/20))
for regimes,a in [(['part','all'],F(8)),(['all','all'],F(1217,100))]:
    f=coefficients(regimes)
    assert residual(f,a)==0
    P=lambda t:1 if t>=10 else t/20
    print('continuum a',a,'risk',1-(P(a)+P(a+4))/2)
