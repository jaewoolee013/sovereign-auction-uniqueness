"""Exact checks for the fixed target-law debt model. Python 3 only.

Finite enumeration uses the two exclusion cutoffs and reports the original
windows, a third window with default in both states, and safe solutions. This is not an exhaustive search over arbitrary Markov strategies.
"""
from fractions import Fraction as F
from itertools import accumulate

beta, delta = F(1, 2), F(4, 5)
endowment, penalty = 20, F(33, 200)
flows = (13, 17)
mean_excluded = F(sum(flows), 2) / (1 - beta)
D0, D1 = [v + beta * mean_excluded for v in flows]
assert (D0, D1) == (28, 32)


def suffix(v):
    return list(accumulate(v[::-1]))[::-1]


def marginal_cont(t):
    return delta - F(24, 5) / (20 - min(t, 8))


def enumerate_window(B, w):
    """Update the direct affine Bellman equation at every repayment threshold."""
    intercept = slope = F(0)
    changes = {}
    for i, (b, a) in enumerate(zip(B, w)):
        mean_x = (b + B[i+1])/2 if i+1 < len(B) else b
        shock = 2*(b-mean_x)-penalty
        intercept += a * (endowment + shock + beta*(D0+D1)/2)
        for D in (D0, D1):
            changes.setdefault(D+b, []).append((a, b, D))
    thresholds = sorted(changes)
    for i, tie in enumerate(thresholds):
        for a, b, D in changes[tie]:
            intercept += a * (delta*b - beta*(b + D))/2
            slope += a * beta/2
        K = intercept/(1-slope)
        if not (36 <= K <= F(363, 10) or F(79, 2) <= K <= F(81, 2) or K >= 42):
            continue
        if tie <= K and (i+1 == len(thresholds) or K < thresholds[i+1]):
            yield K


def verify(B, w, K, h):
    """Use the original auction, state decisions and payoffs to retest the answer."""
    R = [K-b for b in B]
    repays = [(r >= D0, r >= D1) for r in R]
    p = [F(sum(pair), 2) for pair in repays]
    future = [(max(D0, r) + max(D1, r))/2 for r in R]
    risky = K < 42
    risk = sum(a*(1-r) for a, r in zip(w, p))
    third = K < 37
    assert third or all(a for a, _ in repays)
    assert all((b <= K-D1) == action[1] for b, action in zip(B, repays))
    if third:
        assert F(4) <= K-D1 <= F(43, 10) and F(2, 3) < risk < F(3, 4)
        # The quadratic is strictly decreasing throughout [3.9,4.4].
        def G(t):
            return 13*t*t-348*t+1238
        assert G(K-D1-F(6, 5)*h) >= 0 >= G(K-D1+F(6, 5)*h)
    elif risky:
        assert abs(K-40) <= 7*h and abs(risk - F(3, 10)) <= h/5
    else:
        assert abs(K-F(4417, 100)) <= F(23, 5)*h and risk == 0
    sold = suffix(w)
    receipts = suffix([a*r for a, r in zip(w, p)])
    q = [delta*v/a for v, a in zip(receipts, sold)]
    assert all((0 if third else F(2, 5)) <= v <= delta for v in q)
    assert not third or q[-1] == 0
    assert all(a >= b for a, b in zip(q, q[1:]))
    cash = [F(0)]
    for i, (lo, hi) in enumerate(zip(B, B[1:]), 1):
        assert sold[i] >= F(1, 2)
        # Check both endpoints of the block (lo, hi], including the left limit
        # of the error as t decreases to lo. Continuum curves are monotone.
        for t in (lo, hi):
            assert abs(sold[i] - (20-t)/20) <= h/20
            if risky and not third:
                assert abs(q[i] - marginal_cont(t)) <= F(9, 25)*h
                assert delta-q[i] >= F(29, 125)  # 0.232
            elif not risky:
                assert q[i] == delta
        cash.append(cash[-1] + q[i]*(hi-lo))
    assert sold[-1] == F(1, 2)
    # For z<=x, returns excluding the common -2x term strictly increase.
    U = [endowment+c+beta*f-penalty for c, f in zip(cash, future)]
    legal = [v+2*b for v, b in zip(U, B)]
    assert all(a < b for a, b in zip(legal, legal[1:]))
    # For z>x, even the best penalized return loses to issuing zero at any x.
    assert max(U)-100 < U[0]-20
    # Direct integration of chosen returns over all target intervals and atom.
    repay = U[-1]/2
    for i, (a, b) in enumerate(zip(B, B[1:])):
        repay += ((b-a)*U[i] - (b-a)**2)/20
    assert repay == K
    assert all(repay-b == r for b, r in zip(B, R))
    return risk, q[1:], K-D1 in B


def run(label, gaps, aligned=False, special=False):
    h = max(gaps)
    B = [F(0)] + list(accumulate(gaps))
    w = [v/20 for v in gaps]+[F(1, 2)]
    assert min(gaps)>0 and h <= F(1, 20) and B[-1] == 10
    assert sum(w) == 1 and min(w)>0
    Ks = list(enumerate_window(B, w))
    assert len(Ks) >= 3 and Ks[-1]>42 and Ks[0]<37 and any(39<K<41 for K in Ks)
    print(label, 'nodes', len(B), 'mesh', h)
    report = {}
    third_quotes = []
    for K in Ks:
        risk, quotes, tie = verify(B, w, K, h)
        if K < 37:
            third_quotes.append(quotes)
        elif K < 42:
            for v in third_quotes:
                assert min(i-j for i,j in zip(quotes,v)) >= F(233,1000)
        report[K-D1] = risk
        print('  K', K, 'cutoff', K-D1, 'risk', risk, 'first quote', quotes[0], 'node tie', tie)
    if aligned:
        c1 = 8-F(227, 260)*h
        c2 = 8-h*(F(291, 200)-F(3, 200)*h)/(F(13, 10)+h/40)
        assert report[c1] == F(3, 10)
        assert report[c2] == F(3, 10)+h/40
        assert 8-2*h < c2 < 8-h < c1 < 8 and 8 in B
    if special:
        c = F(199, 25)
        assert c in B and 8 in B and report[c] == F(3, 10)
        assert w[B.index(c)] == F(1, 500)
        assert report[F(1292903, 162625)] == F(301, 1000)


if __name__ == '__main__':
    for n in (200, 205, 400, 1000, 201, 307):
        run('uniform', [F(10, n)]*n, aligned=(n%5==0))
    tie_grid = [5]*129 + [4]*34 + [3]*5 + [4]*36 + [3]*20
    run('exact-tie', [F(i, 100) for i in tie_grid], special=True)
    # Split every other cell unevenly, leaving arbitrarily small relative gaps.
    u = F(1, 10**12)
    run('uneven', [F(1, 20), u, F(1, 20)-u]*100)
    print('All exact tests passed.')
