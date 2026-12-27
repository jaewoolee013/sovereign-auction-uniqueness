"""Exact audit of root, mesh, and weight formulas from a debt-by-debt policy enumeration.
Use Python 3. Enumeration proceeds directly over repayment patterns.
"""
from fractions import Fraction as Q
from random import Random

def run(B,tag):
    n=len(B)
    assert B[0]==0 and B[-1]==10
    widths=[b-a for a,b in zip(B,B[1:])]
    assert 0<min(widths) and max(widths)<=Q(1,20)
    h=max(widths)
    mass=[d/20 for d in widths]+[Q(1,2)]
    assert min(mass)>0 and sum(mass)==1
    # Expected shock at the selected floor. On each cell [a,b), 2*(a-X) has mean a-b.
    tastes=[-d-Q(33,200) for d in widths]+[-Q(33,200)]
    mean_shock=sum(p*x for p,x in zip(mass,tastes))
    # Compute the Bellman RHS by direct conditional price, cumulative proceeds,
    # continuation in each state, and the mean shock.
    hs=[]
    ls=[]
    for m in range(n):
        # state 0 repays, state 1 repays through index m.
        tails=Q(0)
        payments=Q(0)
        q=[None]*n
        for j in range(n-1,-1,-1):
            tails+=mass[j]
            payments+=mass[j]*Q(4,5)*(1 if j<=m else Q(1,2))
            q[j]=payments/tails
        receipts=[Q(0)]
        for j,d in enumerate(widths,1):
            receipts.append(receipts[-1]+q[j]*d)
        coeff=[Q(1) if j<=m else Q(1,2) for j in range(n)]
        const=[-b if j<=m else (32-b)/2 for j,b in enumerate(B)]
        annuity=sum(p*a for p,a in zip(mass,coeff))/2
        flow=20+mean_shock+sum(p*(cash+b/2) for p,cash,b in zip(mass,receipts,const))
        K=flow/(1-annuity)
        if K<28+10: continue
        if any((j<=m)!=(K-b>=32) for j,b in enumerate(B)): continue
        assert all(q[j]>=q[j+1] for j in range(n-1))
        assert (K==20+mean_shock+sum(p*(r+(K-b+max(K-b,Q(32)))/4)
            for p,r,b in zip(mass,receipts,B)))
        if m==n-1:
            assert q[-1]==Q(4,5) and abs(K-Q(4417,100))<=Q(23,5)*h
            hs.append(K)
        elif Q(79,2)<=K<=Q(81,2):
            assert q[-1]==Q(2,5) and abs(K-40)<=7*h
            ls.append(K)
    assert len(hs)==1 and ls
    print(tag,'levels',n,'mesh',h,'min_gap',min(widths),'all_repay',hs[0],
          'low_count_inside_window',len(ls),'low_intercepts',[str(z) for z in ls])

run([Q(i,20) for i in range(201)],'uniform')
r=Random(1729)
run(sorted(set([Q(i,20) for i in range(201)]+[Q(r.randint(1,99999),10000) for i in range(16)])),'irregular')
run(sorted([Q(i,20) for i in range(201)]+[Q(8)+Q(1,10**9),Q(10)-Q(1,10**9)]),'clustered')
print('All tests passed. Enumeration covers only the indicated decision pattern.')
