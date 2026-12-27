"""Timing diagnostic for the alternative calibration b = 24 / kappa. Run with Python 3."""
from math import exp, expm1, log, log1p

BETA, DELTA, K = .01, .8, 24.
D = tuple(-h - BETA*.7/(1.-BETA) for h in (1., .4))
EULER = .577215664901532860606512090082402431


def lse(x, y):
    return max(x,y) + log1p(exp(-abs(x-y)))


def ein(theta):
    """Integral (0,exp(theta)) of (1-exp(-x))/x, the scaled option payoff."""
    z = exp(theta)
    if z <= 4.:
        total, term = 0., z
        for n in range(1,100):
            total += term/n
            if abs(term/n) < 1e-17*abs(total):
                break
            term *= -z/(n+1)
        return total
    # For larger z, Ein(z) = theta + Euler + E1(z).
    # Ignore E1 once its upper bound exp(-z)/z is negligible.
    if z >= 40.:
        return theta + EULER
    # Backwards evaluation of the continued fraction for exp(z)*E1(z).
    den = z + 1. + 2.*90
    for i in range(90,0,-1):
        den = z + 2.*i - 1. - i*i/den
    return theta + EULER + exp(-z)/den


def check_integration():
    # Separate midpoint quadrature in the survival-probability representation.
    for theta in (-4., .2, log(4.), log(4.001), 2., 4., 7.):
        n = 80000
        step = (max(theta,0.)+40.)/n
        estimate = step*sum(-expm1(-exp(theta-(i+.5)*step)) for i in range(n))
        assert abs(estimate - ein(theta)) < 1e-8
    print("Independent midpoint check of option payoffs passed")


def flows(b, gamma, q):
    r, base = 1.-gamma, 1.+b
    def flow(i,j):
        a = log1p(b*(q*j-i)/base)
        return (base**r*expm1(r*a)/r if r else a)/b
    return [[flow(i,j) for j in (0,1)] for i in (0,1)]


def evaluate(b, gamma, q, post):
    a = flows(b,gamma,q)
    v = [0.,0.]
    for _ in range(50):
        y = [[a[i][j]+BETA*v[j] for j in (0,1)] for i in (0,1)]
        m = [lse(K*x0,K*x1)/K for x0,x1 in y]
        if post:
            ex = [[d+ein(K*(mi-d))/K for d in D] for mi in m]
        else:
            ex = [[max(d,mi+EULER/K) for d in D] for mi in m]
        w = [.5*sum(row) for row in ex]
        if max(abs(u-t) for u,t in zip(w,v)) < 2e-15:
            break
        v = w
    else:
        raise ArithmeticError("Bellman iteration did not converge")
    theta = [[K*(mi-d) for d in D] for mi in m]
    margins = [[t/K+EULER/K for t in row] for row in theta]
    p = [[-expm1(-exp(t)) for t in row] for row in theta] if post else [
        [float(x>0.) for x in row] for row in margins]
    # The winning identity is independent of the Gumbel maximum.
    prob_b = [1./(1.+exp(K*(x0-x1))) for x0,x1 in y]
    sales = [p[i][s]*prob_b[i] for i in (0,1) for s in (0,1)]
    assert all(0. < x < 1. for x in prob_b)
    assert sales[0] > 0. and sales[1] > 0.
    if post:
        assert all(x > 0. for x in sales)
    price = DELTA*.5*sum(p[1])
    log_gap = log(DELTA*.5)+lse(*[-exp(t) for t in theta[1]]) if post else None
    return price, log_gap, margins, sales


def check_case(kappa, share):
    b = K/kappa
    eta = min(1.,.01/log1p(1.8*b))
    gamma = share*eta
    print(f"\nkappa={kappa:g} b={b:.9g} eta={eta:.9g} gamma={gamma:.9g}")
    for q in (.4,.8):
        price, _, margins, sales = evaluate(b,gamma,q,False)
        assert price == q and min(margins[0]) > 0. and margins[1][0] > 0.
        assert (margins[1][1] < 0. if q == .4 else margins[1][1] > 0.)
        print(f" pre  q={q:.1f}  state-1 due-b margin={margins[1][1]:+.8f}"
              f"  active menus={sum(s>0 for s in sales)}")
    def residual(t):
        # Here F is the pricing operator before subtracting q. A positive residual means F(q)>q.
        return t-evaluate(b,gamma,DELTA-exp(t),True)[1]
    ts = [log(DELTA-q) for q in (.3,.5,.7)]
    log_gap_8 = evaluate(b,gamma,.8,True)[1]
    ts.append(log_gap_8-2.)
    vals = [residual(t) for t in ts]
    assert all(x*sgn > 0 for x,sgn in zip(vals,(1,-1,1,-1)))
    print(f" post endpoint log(.8-F(.8))={log_gap_8:.9g}")
    for n, (lo,hi) in enumerate(zip(ts,ts[1:]),1):
        sign = 1. if residual(lo)>0. else -1.
        for _ in range(90):
            t = .5*(lo+hi)
            if sign*residual(t) > 0.:
                lo = t
            else:
                hi = t
        t = .5*(lo+hi)
        q = DELTA-exp(t)
        _, _, _, sales = evaluate(b,gamma,q,True)
        assert abs(residual(t)) < 5e-10 and abs(lo-hi) < 5e-12
        qtext = f"{q:.12f}" if q < .8 else f".8 - {exp(t):.6e}"
        print(f" post root {n}  q={qtext}  log gap={t:.9g}"
              f"  min sale probability={min(sales):.11g}")


if __name__ == "__main__":
    check_integration()
    for kappa in (.001, 1., 1000., 1.e6):
        for share in (0., .5, .999999):
            check_case(kappa,share)
    print("\nPASS, all 12 cases. Floating-point checks only. The formal theorem uses different parameters.")
