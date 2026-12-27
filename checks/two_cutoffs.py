"""Exact checks for the two-cutoff branch and aligned grids.
Uses exact rational arithmetic only. Labels are region counts, never global counts.
"""
from fractions import Fraction as Q
from bisect import bisect_right
from random import Random

p=Q(1,2)
delta=Q(4,5)
disc=Q(1,2)
dvals=(28,32)
fee=Q(33,200)
def cont_res(c):
    """Twice bellman residual at zero, directly integrating piecewise valuations."""
    K=32+c
    def net(z,R): # current funds plus discounted future utility at this issuance
        return delta*z*sum(R)*p + disc*sum(K-z if r else d for d,r in zip(dvals,R))*p
    out=Q(20)-fee-K
    cuts=[Q(0),c,c+4,Q(10)]
    for l,u in zip(cuts,cuts[1:]):
        m=(l+u)/2
        out+=(u-l)*net(m,[K-m>=v for v in dvals])/20 # midpoint exact on affine pieces
    out+=p*net(10,[K-10>=v for v in dvals])
    return 2*out

def poly(c): return (1238-348*c+13*c*c)/200
for j in range(151):
    c=Q(350+j,100)
    assert cont_res(c)==poly(c)
lo,hi=Q(4),Q(43,10)
assert cont_res(lo)>0>cont_res(hi)
for _ in range(70):
    m=(lo+hi)/2
    if cont_res(m)>0: lo=m
    else: hi=m
assert cont_res(lo)>0>cont_res(hi)
print('continuum root bracket',lo,hi,'width',hi-lo)
def rate(a,t):
    # states repay with thresholds a, a+4. Atom never repays on this branch.
    return delta*p*sum(max(0, v-t) for v in (a,a+4))/(20-t)

def audit(B,label,aligned):
    n=len(B)
    gaps=[b-a for a,b in zip(B,B[1:])]
    h=max(gaps)
    assert min(gaps)>0 and h<=Q(1,20) and B[0]==0 and B[-1]==10
    w=[d/20 for d in gaps]+[p]
    assert sum(w)==1
    mean_taste=-fee-sum(x*d for x,d in zip(w,gaps))
    def book(K):
        numer=denom=Q(0)
        q=[None]*n
        for j in reversed(range(n)):
            denom+=w[j]
            numer+=w[j]*delta*p*sum(K-B[j]>=v for v in dvals)
            q[j]=numer/denom
        cash=[Q(0)]
        for k,d in enumerate(gaps,1): cash.append(cash[-1]+q[k]*d)
        risk=1-numer/delta
        rhs=20+mean_taste+sum(mass*(cash[j]+disc*p*sum(max(K-B[j],v) for v in dvals))
            for j,mass in enumerate(w))
        return rhs-K,q,risk
    # Affine Bellman equation in each fixed regime. Compute coefficients from
    # cumulative masses and first moments only. Check each candidate vs book().
    W=[Q(0)]
    M=[Q(0)]
    for j,b in enumerate(B):
        W.append(W[-1]+w[j])
        M.append(M[-1]+w[j]*b)
    def all_roots(left,right):
        # right excluded, equalities imply repayment
        knots=sorted({left,right}.union(b+v for b in B for v in dvals if left<b+v<right))
        for a,b in zip(knots,knots[1:]):
            flow=20+mean_taste
            annuity=Q(0)
            for v in dvals:
                cut=bisect_right(B,a-v)
                flow+=p*((delta-disc)*M[cut]+disc*(1-W[cut])*v)
                annuity+=disc*p*W[cut]
            K=flow/(1-annuity)
            if a<=K<b:
                err,q,risk=book(K)
                assert err==0 and all(x>=y>=0 for x,y in zip(q,q[1:]))
                yield K-32,q,risk
    thirds=list(all_roots(Q(71,2),Q(37)))
    assert thirds
    for c,q,r in thirds:
        assert max(abs(c-lo),abs(c-hi))<=6*h
        assert max(abs(r-(18-t)/20) for t in (lo,hi))<=Q(2,5)*h
        assert q[-1]==0
        # Each discrete quote is constant on (l,u], continuum is nonincreasing
        # in t and nondecreasing in its threshold. Cross-corner tests suffice.
        for j in range(1,n):
            assert rate(hi,B[j-1])-q[j]<=Q(18,25)*h
            assert q[j]-rate(lo,B[j])<=Q(18,25)*h
    original=list(all_roots(Q(79,2),Q(81,2)))
    for c,q,r in original:
        for a,q2,r2 in thirds:
            assert min(x-y for x,y in zip(q[1:],q2[1:]))>=Q(9,50)
    if aligned and n==206:
        print("206 level cutoffs",[(str(c),str(r),bisect_right(B,c),bisect_right(B,c+4)) for c,q,r in thirds])
    if aligned:
        assert 8 in B and (8-h) in B
        c1=8-Q(227,260)*h
        c2=8-h*(Q(291,200)-Q(3,200)*h)/(Q(13,10)+h/40)
        assert (c1,Q(3,10)) in [(c,r) for c,q,r in original]
        assert (c2,Q(3,10)+h/40) in [(c,r) for c,q,r in original]
        assert c2<c1<8
        # Negative controls. Suppressing either h-dependent correction changes the equation.
        for bad in [8-h*Q(291,200)/(Q(13,10)+h/40),8-h*(Q(291,200)-Q(3,200)*h)/Q(13,10)]:
            assert book(bad+32)[0]!=0
    print(label,'levels',n,'h',h,'two-threshold roots in [3.5,5)',len(thirds),
          'one-threshold roots in [7.5,8.5)',len(original),
          'first two-threshold (cutoff,risk)',str(thirds[0][0]),str(thirds[0][2]))
for m in [200,205,400,1000]:
    audit([Q(10*j,m) for j in range(m+1)],'aligned',True)
B=[Q(j,20) for j in range(201)]
rng=Random(1701)
audit(sorted(set(B+[Q(rng.randint(1,10**6-1),10**5) for i in range(61)])),'irregular',False)
audit(sorted(set(B+[Q(k)+Q(1,10**12) for k in range(10)])),'clustered',False)
print('PASS. Distinct roots can converge together. Finite tests do not establish global counts.')
