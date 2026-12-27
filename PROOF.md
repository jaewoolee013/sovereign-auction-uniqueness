# Fixed economies and the timing of information in sovereign debt auctions

**Jaewoo Lee · Research note · 27 December 2026 · v0.2.0**

[Repository overview and attribution](README.md) · [Formal result index](#9-from-assumptions-to-declarations)

## 1. Questions and results

Competitive lenders pay their own bids for the units they receive. Successive units can command different prices. A unit sells only if the issuer chooses at least that much debt. This selection matters even if every new bond has the same contractual payoff. An equilibrium must satisfy both current auction clearing and the recursion for future decisions.

**A. Fixed economy.** The construction specifies one economy and one probability law over functions of the quantity issued. For every finite, strictly increasing grid from 0 to 10 of maximum gap at most $`1/20`$, there are at least three stationary Markov outcomes. The prices differ at every positive rank. All three are positive on an initial interval. All three have counterparts on the full interval. A pair uses strictly positive bids throughout. The third uses zero bids on a terminal interval. There is no need to vary the public-state probabilities with the last gap. On a particular 206-point grid the lower bound is five.

This result depends on specifying what is held fixed. Uncentered independent Gumbel shocks of the same scale on every grid point give the opposite conclusion under a bounded-loss condition. On sufficiently fine grids the new specification implies universal strict repayment and uniquely determines the economic outcomes listed in section 7.

**B. Timing.** For every inverse Gumbel scale $`\kappa>0`$ there is one fixed two-debt economy and a number $`\eta>0`$ such that for every $`\gamma\in[0,\eta)`$, pure decisions before learning the issue shocks give exactly the two attainable transaction prices $`2/5,4/5`$. Learning them before deciding whether to default permits at least one actual equilibrium price in each of $`(.3,.5),(.5,.7),(.7,.8)`$. The last two intervals exclude both pre-observation prices. No upper bound on the number of post-observation equilibria is asserted.

The model has a government and competitive price-taking lenders. The objects being counted are aggregate economic outcomes. The same price can support different allocations to individual bidders. Results A and B use separate calibrations. The timing experiment within B holds its calibration fixed.

## 2. Common auction, states and timing

At a public state $`s`$ and inherited debt $`b`$, full repayment costs $`b`$. All bonds mature in one period. A default yields zero on outstanding bonds and permanent exclusion. Exclusion consumption is endowment net of spending. The additional utility loss $`h_s`$ is paid each period, with the public state redrawn even during exclusion. There is no taste payoff on default. The value in permanent exclusion satisfies

```math
D_s= u(y)-h_s+\beta \mathbb E_s D_{s'} .
```

The displayed exclusion equation uses zero spending. Section 7 allows spending, with the exclusion flow averaged over its conditional distribution. In A and B the two states are independent fair draws. A lender discounts by $`\delta`$, independently of the government's $`\beta`$.

When an auction takes place, the issuer observes the bid schedule and the private shock before choosing a quantity. Bids are ranked in weakly decreasing order. Receipts from a prefix of size $`z`$ are $`C(z)=\int_0^z q(t)\,dt`$, with the corresponding lot sum on a grid. For every positive rank $`t`$, with $`A`$ the event that the auction opens, zero profit requires

```math
q(t)\Pr(A,Z\ge t)=\delta\,\mathbb E[1_{\{A,Z\ge t\}}Q(s',Z)].
```

Here $`Q(s',Z)`$ is the expected unit payment at maturity conditional on the next public state and obligation, integrating over the next private draw when appropriate. Public conditioning is suppressed. In A the auction law is specified conditional on repayment. At inherited debt zero all constructed outcomes in A open the auction in both public states. Off-path repayment auctions are also specified. In B the post-observation sale event explicitly includes $`A`$.

| Primitive or decision | A, target law | B, before observation | B, after observation |
|---|---|---|---|
| Debt | A grid with both endpoints, or the full interval | $`0,b`$ | Same |
| $`y,\beta,\delta`$ | $`20,1/2,4/5`$ | $`b+1,1/100,4/5`$ | Same |
| Default costs in utility | $`7,3`$ | $`b,2b/5`$ | Same |
| Utility | $`u(c)=c`$ | Normalized CRRA | Same |
| Private taste | One target, correlated across quantities | Two independent Gumbels | Same |
| Government at default decision | Public information only | Public information only | Public information and both shocks |
| Lenders | Public state, inherited debt and opening | Same | Same, so opening is informative |
| Ties | Repay on default margin | Either pure choice allowed, strict examples | Default at the participation tie, zero at an issue tie, both null |
| Sale | Prefix on repayment | Positive issue on repayment | Repayment intersected with positive issue |

The finite book covers the menu. A zero order earns zero. Issuing any positive quantity requires accepting the highest bids up to the clearing price, with partial acceptance possible at a tied price. The finite equilibrium definition in [OR02Source.lean](OR02Source.lean) checks feasible outcomes, government optimality, measurable choices and unit zero profit. In the continuum the schedule itself is the book. A feasible fill of volume $`z`$ is any measurable subset of $`(0,10]`$ of Lebesgue measure $`z`$. The prefix has at least as much revenue as any such set. Indeed the part removed from the prefix has the same volume as the part added above $`z`$, and its prices are weakly larger. This verifies optimality against a larger set of deviations than priority clearing requires.

## 3. The common target process and exact reduction

Draw $`X`$ independently in every period with law $`\nu=\tfrac12 U[0,10]+\tfrac12\delta_{10}`$. On repayment the payoff increment for choosing $`z`$ is

```math
e(X,z)=
\begin{cases}
2(z-X)-33/200 & z\le X,\\
-100-33/200 & z>X .
\end{cases}
```

There is no grid-specific recentering. On a grid $`G=(B_0,\ldots,B_m)`$ restrict this same random function to the available coordinates. In particular this law does not have independent coordinates. Set $`Z=\max\{B_j:B_j\le X\}`$, or $`Z=X`$ in the continuum. With $`\Delta_j=B_{j+1}-B_j`$ the grid masses are $`\Delta_j/20`$ for $`j<m`$ and $`1/2`$ at $`m`$. All are positive. Every open subinterval of the continuum has positive probability. The atom at ten supplies a uniform lower bound $`1/2`$ on the probability of selling any positive rank.

Exclusion gives $`\bar D=15+\bar D/2=30`$ and $`D_0=28,D_1=32`$. Seek a repayment value $`R(b)=K-b`$. Then $`V_s(z)=\max(K-z,D_s)`$. Repay precisely when $`z\le K-D_s`$. Write $`c=K-32`$. The thresholds are $`c+4,c`$. Omit a threshold from the following sums if it is at least ten. Define

```math
p(z)=1-\tfrac12\sum_{r\in J}1_{\{z>r\}},\qquad
\bar V(z)=K-z+\tfrac12\sum_{r\in J}(z-r)_+ .
```

The set $`J`$ has zero, one or two active thresholds. With $`S(t)=\Pr(Z\ge t)`$ and $`T(r)=\Pr(Z>r)`$, the schedule is

```math
q_G(t)=\frac45-\frac25\sum_{r\in J}\frac{\min(S(t),T(r))}{S(t)} .
```

The intersection of two upper tails has mass equal to the smaller mass. This explains both the strict inequality at a default threshold and the weak inequality at a sale rank. The schedule is nonincreasing, takes values in $`[0,.8]`$, and satisfies each unit's zero-profit identity. Grid lots have lengths $`\Delta_j`$. The formal construction uses sorted bids. For a given issue size all feasible clearings give the same total payment. The issue choice is measurable and optimal even for shock vectors outside the support.

**Optimality.** A quantity increase of $`v>0`$ below the target raises the shock payoff by $`2v`$, never decreases receipts and costs at most $`v/2`$ in discounted continuation. Overshooting loses at least 80 in taste relative to zero, gains at most 8 in receipts and cannot improve continuation. Hence the largest available quantity below or equal to the target is the unique optimal quantity. A price tie can still give several fills. No bidder identity enters the argument.

**Bellman equation.** Reverse the order of summation over lots and realized choices, or integrate the survival-weighted bids. This gives

```math
\mathbb E C(Z)=\frac45\mathbb E[Zp(Z)].
```

Write $`m=\mathbb E Z`$, $`e_0=15/2-m`$, $`L_Z(r)=\mathbb E[Z1_{\{Z>r\}}]`$ and $`U_Z(r)=\mathbb E[(Z-r)_+]`$. The chosen shock has mean $`-2e_0-33/200`$. Substituting into
$`K=20+\mathbb E C(Z)-2e_0-33/200+\tfrac12\mathbb E\bar V(Z)`$ yields

```math
H_Z=40-\frac{33}{100}+\frac35m-4e_0,\qquad
K=H_Z+\sum_{r\in J}\left(-\frac45 L_Z(r)+\frac12 U_Z(r)\right). \tag{1}
```

All quantities in (1) refer to the same law. Conversely the finite implementation lemmas and the direct continuum checks verify each equilibrium condition for the solutions below. In particular a scalar root alone is insufficient until its threshold region and the book implementation are checked.

## 4. Three continuous outcomes

For $`0\le r<10`$,

```math
S(t)=(20-t)/20,\quad T(r)=(20-r)/20,\quad
L_X(r)=5+(100-r^2)/40,\quad U_X(r)=(10-r)/2+(10-r)^2/40 .
```

At $`r=10`$ the strict default tail is empty. Retaining the endpoint atom in the other cases is essential.

| Outcome | Repayment intercept | Active thresholds | Next default probability after an auction that opens |
|---|---:|---|---:|
| H | $`44.17`$ | None | $`0`$ |
| L | $`40`$ | $`8`$ | $`3/10`$ |
| T | $`32+a`$ | $`a,a+4`$ | $`(18-a)/20`$ |

For H, $`H_X=44.17>42`$. For L the right side of (1) less $`32+c`$ is

```math
(8-c)(496-13c)/400 .
```

Thus $`c=8`$ lies in the one-threshold region. For T the residual is

```math
P(c)=6.19-1.74c+.065c^2,\qquad
a=(174-\sqrt{14182})/13\in[4,4.3].
```

Here both thresholds lie strictly inside the interval. The next default probability is about 0.6888007793. This is a probability for the next period conditional on an auction opening today.

At rank $`t`$ write $`A(r,t)=(20-r)/(20-\min(t,r))`$. The three prices are $`4/5`$, $`4/5-(2/5)A(8,t)`$ and $`4/5-(2/5)(A(a,t)+A(a+4,t))`$. H exceeds L by at least $`6/25`$. Since $`a<8`$, $`A(a,t)\ge A(8,t)`$. Also $`A(a+4,t)\ge 11.7/20`$. Thus L exceeds T by at least $`117/500`$. On $`(0,1]`$ even T pays at least $`1/5`$. At and above $`a+4`$ its price is zero. Both states default above that amount and the exact interior tie has mass zero. The third solution uses the ability to sell at zero. The first pair never requires it. Each profile has the same issue law and distinct proceeds. Conditional on an auction opening, the mean face value issued is $`15/2`$ in every case. Integrating the accepted prices gives expected cash $`6`$ for H, $`91/25`$ for L and $`(a^2+(a+4)^2)/100`$, about $`0.85476`$, for T.

The continuous proofs check the integral of the prefix, its priority and dominance, integrability, positive consumption, expected continuation, the issuer's optimum, the unit payment equation, market exclusion and the decision rule on every inherited debt. This model extends the finite competitive auction to a continuous menu. Strategic bidding by a fixed number of players lies outside the model.

## 5. Every fine grid and every vanishing-mesh sequence

Fix the primitives of section 3 once. Let $`h`$ bound every consecutive gap, with $`0<h\le1/20`$. No nesting, regular spacing or lower bound on the smallest gap is imposed. The common coupling gives $`0\le X-Z\le h`$. Consequently

```math
44.17-4.6h\le H_Z\le44.17,\qquad
0\le U_X(r)-U_Z(r)\le h.
```

For the thresholds used below, $`r+h<10`$. The lower bound
$`L_Z(r)\ge L_X(r+h)-h`$ follows by restricting to $`X>r+h`$. For $`r\le9`$, $`L_X(r)-L_X(r+h)=(2rh+h^2)/40\le h/2`$. Therefore $`0\le L_X(r)-L_Z(r)\le 3h/2`$. This asymmetric error is important because the losses appear with a negative sign in (1).

For L let $`f_Z(c)`$ denote the right side of (1) minus 32 with $`J=\{c\}`$ on $`[7.5,8.5]`$. Its error relative to $`f_X`$ lies in $`[-5.1h,1.2h]`$. The continuous residual has opposite signs at the endpoints, with magnitudes greater than .48. The finite residual thus has the same endpoint signs. It can jump when a grid point ceases to default, so applying a continuous intermediate value theorem to the grid response would be invalid. Instead set

```math
T_Z(c)=\tfrac23(f_Z(c)+c/2).
```

Since $`L_Z`$ decreases weakly and $`U_Z`$ is 1-Lipschitz and nonincreasing, this map is isotone. The endpoint inequalities make it a self-map of the closed interval. By the Knaster–Tarski theorem its least fixed point exists in the complete lattice and solves $`f_Z(c)=c`$, with the strict default convention maintained. The factorization in section 4 bounds $`|c-8|\le7h`$.

For T let $`g_Z`$ be the right side minus 32 with thresholds $`c,c+4`$, on $`[3.5,5]`$. The same estimates give

```math
|g_Z(c)-c-P(c)|\le 5.6h .
```

The absolute residuals at the endpoints exceed $`5.6/20`$, with positive sign at the left endpoint and negative at the right. Now $`(g_Z(c)+c)/2`$ is isotone and a self-map because there are two excess terms. This gives a root $`c_G`$. On the indicated range,

```math
|P(c)-P(a)|=|c-a|\left(1.74-.065(c+a)\right)\ge |c-a|,
```

so $`|c_G-a|\le6h`$. The H root is $`H_Z`$ itself, strictly above 42. The bounds place every branch in its required threshold region. The finite-grid Markov implementation has no remaining root hypothesis.

For any rank $`t\in(0,10]`$, $`1/2\le S_G(t)`$ and $`0\le S(t)-S_G(t)\le h/20`$. Near ten, use the atom to preserve this lower bound. A threshold error at most $`7h`$, plus the floor error, changes strict-tail mass by at most $`8h/20`$. The minimum of the two tail masses changes by at most the larger error. For one cutoff write $`p_G S_G=.8S_G-.4A_G`$, $`pS=.8S-.4A`$, with $`A`$ the joint mass. Then

```math
|(p_G-p)S_G|\le (.8-p)|S_G-S|+.4|A_G-A|\le .18h.
```

Dividing by $`S_G\ge1/2`$ gives $`.36h`$. The two-cutoff schedule is the sum of two one-cutoff schedules less .8. The same argument twice gives the T bound.

| Error from continuous profile | H | L | T |
|---|---:|---:|---:|
| Repayment intercept | $`4.6h`$ | $`7h`$ | $`6h`$ |
| Uniform rank price | $`0`$ | $`.36h`$ | $`.72h`$ |
| Next default probability | $`0`$ | $`.2h`$ | $`.4h`$ |
| Realized issue under the same draw | $`h`$ | $`h`$ | $`h`$ |
| Cash from actual sales | $`22h/5`$ | $`22h/5`$ | $`8h`$ |

On every such grid the H to L gap is at least .22 and the L to T gap is at least .18. The latter uses $`.234-1.08h\ge.18`$. T pays at least .16 throughout $`(0,1]`$. Thus the separation survives on a fixed interval of positive prices. Next default risks are zero, within $`h/5`$ of .3, and strictly above .65, respectively.

For **every** sequence $`G_i`$ as above, allowing arbitrary early coarse grids with the required endpoints and $`\mathrm{mesh}(G_i)\le h_i\to0`$, there are sequences $`H_i,L_i,c_i`$ converging to $`44.17,40,a`$, respectively. They implement this triple for all sufficiently large $`i`$. The issued quantity converges at every target under the common coupling. Default actions require a separate check at ties. The bounds are uniform in the sale rank. Equal subdivisions with $`m`$ gaps have mesh $`10/m\to0`$. This supplies a concrete nonempty family. There is no assertion that every possible selection of equilibria converges.

**Realizations and ties.** For H and L the same actual books and realized choices have receipt error at most $`22h/5`$, payoff error at most $`57h/5`$ and repayment and continuation value errors at most $`8h`$ at floored inherited debt. Receipts use each lot's actual bid times its volume. The price error contributes at most $`10(.36h)`$, and the final quantity error contributes at most $`.8h`$. The issuer's current consumption error adds $`h`$ for inherited debt, continuation contributes at most $`4h`$, and selected taste at most $`2h`$. Actions agree when the limiting repayment margin exceeds $`8h`$ in absolute value. At the only L tie, state 1 and debt 8, the floor of $`8-7h`$ lies within $`8h`$ and has the required repayment action. The continuous equilibrium for T also specifies repayment at a tie. For the T book, consider a grid lot from $`u`$ to $`v`$ with bid $`p`$. Its contribution lies within $`.72h(v-u)`$ of the integral of the limiting price over that lot. The priority clearing identity telescopes these contributions, including tied and zero bids. Thus the receipt error up to the issued quantity is at most $`10(.72h)`$. Replacing this quantity by the target costs at most $`.8h`$, giving $`8h`$ for actual receipts. This bound holds with the Markov books selected for T, for every target including ten.

## 6. Additional finite solutions and the failure of direct tie convergence

On a uniform grid with step $`0<h\le 1/20`$ containing 8 and $`8-h`$, let $`t`$ be the first grid point strictly above $`c`$. For an affine function $`rx+d`$ the exact upper-tail sum is

```math
\mathbb E[1_{\{Z>c\}}(rZ+d)]
=\frac{(10-t)(r(10+t-h)+2d)}{40}+\frac{10r+d}{2}.
```

This follows by telescoping successive differences of $`(x-t)(r(x+t-h)+2d)/40`$ above $`t`$. The atom supplies the last term. In particular $`\mathbb E Z=7.5-h/4`$. Substitution in (1) gives the two L cutoffs

```math
c_1=8-\frac{227h}{260},\qquad
c_2=8-h\,\frac{291/200-3h/200}{13/10+h/40}.
```

The first belongs to $`[8-h,8)`$, the second to $`[8-2h,8-h)`$. Their default risks are $`.3`$ and $`.3+h/40`$. Both default at state 1 and debt 8 on the grid. At that exact point, the continuous solution L prescribes repayment at a tie. In particular, uniform convergence of repayment policies is false along these selections. The family with $`5k+5`$ gaps for each integer $`k\ge39`$ realizes these hypotheses. Together with H and T this gives at least four grid outcomes, of which two approach the same L profile in value and price.

For $`k=40`$, there are 205 gaps, $`h=2/41`$. Two exact T cutoffs lie at $`1191129/283720`$ and $`237757/56826`$. For the former the first nodes strictly beyond the two cutoffs have indices 87 and 169, for the latter 86 and 168. The affine formula applied to each cutoff verifies both fixed points. The five strictly ordered probabilities are

```math
0<\frac3{10}<\frac{247}{820}<\frac{141}{205}<\frac{283}{410}.
```

Each has an actual Markov witness. This is a lower bound on one finite menu.

**Simpler all-grid illustration.** Independently of the target process, the two functions $`2z-10`$ and $`-2z-10`$, each drawn with probability one half, give optimal choices 10 and 0 on every endpoint-containing menu and on the interval. The slope of taste dominates the change in discounted continuation and receipts. The selected shock averages zero. With prices $`.8,.4`$ the intercepts are $`43,39.6`$, respectively. At the low intercept state 1 defaults above 7.6, and state 0 always repays. This second fixed law works even on the coarsest grid but leaves intermediate quantities unused.

## 7. Uncentered iid Gumbels on the points of a menu

Let $`N`$ be the number of points and $`\kappa>0`$. Each choice has a fresh independent draw of CDF $`\exp(-\exp(-\kappa x))`$. No draw is attached to default. Let $`m_\kappa`$ be its mean. Multiplying the cumulative distribution functions shows that the maximum of the shifted shocks has the distribution of one draw shifted by $`\log\sum_j\exp(\kappa v_j)/\kappa`$. The formal development proves integrability and the expectation identity.

Use the full-coverage [finite Markov market](OR02Dynamic.lean) with finite public states and finite, conditionally positive-probability private spending types. Default precedes spending information and tastes. Assume full maturity, permanent exclusion, nonnegative debt, $`0\le\beta<1`$, $`0<\delta\le1`$ and a uniform bound $`K_0`$ such that

```math
u(y_s-g_{sx})-h_s-u(y_s-g_{sx}-b+r)\le K_0
```

for every inherited debt, choice $`z`$, type and $`0\le r\le z`$. A common bound over all menus is needed for the refinement statement. If

```math
m_\kappa+\log(N)/\kappa>K_0, \tag{2}
```

then an equilibrium exists and all equilibria have strict repayment everywhere, unit claim value 1 and price $`\delta`$ on all positive ranks through the largest debt. Values and conditional choice laws are uniquely determined on each such grid.

To see necessity of these outcomes within the stated region, use positive selection probabilities and the equilibrium pricing equation for each unit. Bond payoffs lie in $`[0,1]`$, so proceeds are between zero and new face value. Every continuation option dominates exclusion. Each deterministic repayment score is therefore bounded below by its corresponding exclusion flow plus discounted exclusion continuation less $`K_0`$. Taking the expected maximum adds at least $`m_\kappa+\log(N)/\kappa`$. Inequality (2) forces strict repayment. Lenders must therefore price all active units at $`\delta`$.

For existence, propose those prices and iterate the joint operator on repayment and exclusion values, using $`\max(R,D)`$ in future utility. Coordinatewise maximum, averaging and expected maximum are nonexpansive in sup norm. This operator has modulus $`\beta`$. At its unique fixed point the strict comparison just proved validates the proposed repayment rule. The constant-price logit market lifts to a feasible bid book. Conversely every equilibrium solves this same fixed-point problem, with the same conditional choice law. This does not identify unused bids, allocation of tied lots or joint laws of arbitrary outcome records.

On the section 3 fundamentals $`K_0=7`$ suffices, because $`b-r-h_s\le10-3`$. A gap bound $`h`$ implies $`(N-1)h\ge10`$. Thus for each fixed $`\kappa`$ all sufficiently fine menus satisfy (2). The result is a sufficient regime, with no converse at the threshold. Subtracting only the one-draw mean leaves $`\log N/\kappa`$. A cell-weight shift $`\log w_j/\kappa`$ changes the log-sum and defines a different model. Neither this collapse nor the correlated-target construction decides multiplicity for every weighted-logit discretization.

## 8. Information timing on the same finite economy

For a fixed $`\kappa>0`$, let $`\varepsilon_0,\varepsilon_1`$ be independent Gumbels as in section 7 and put

```math
M=\mathbb E(|\varepsilon_0|+|\varepsilon_1|),\qquad b=1000M+1 .
```

This definition is finite and $`M<b/1000`$. The conditional law given the public state is unchanged by the timing intervention. Use

```math
u_\gamma(c)=\frac{c^{1-\gamma}-1}{1-\gamma}\quad(\gamma\ne1),\qquad u_1(c)=\log c .
```

For all sufficiently small $`\gamma\ge0`$ there is a common bound

```math
|u_\gamma(c)-(c-1)|\le b/1000\quad(1\le c\le1+2b). \tag{3}
```

This follows by joint continuity at risk neutrality on a compact consumption interval. The interval of risk aversion may depend on $`b`$. It is common to the candidate prices and equilibria. There is no numerical lower bound on its width in the main theorem.

Write $`i=0,1`$ for the inherited amount $`ib`$ and $`t`$ for a proposed price. Let $`\bar V_j=(V_{0j}+V_{1j})/2`$. Set

```math
a_i=u_\gamma(1+b-ib)+.01\bar V_0,\quad
c_i=u_\gamma(1+b-ib+tb)+.01\bar V_1,\quad
R_i=\max(a_i+\varepsilon_0,c_i+\varepsilon_1).
```

The default value is $`D_s=u_\gamma(1+b)-h_s+.01\bar D`$ with $`\bar D=(u_\gamma(1+b)-.7b)/.99`$. The two government maps at a trial price are

```math
T^{\rm pre}_{si}(V)=\max(D_s,\mathbb E R_i),\qquad
T^{\rm post}_{si}(V)=\mathbb E\max(D_s,R_i).
```

Each has modulus .01 in the sup norm. Use its own unique fixed point at every trial price. This solves the continuation problem separately for each candidate. With positive consumption, the post value is continuous in $`t`$ on $`[.3,.8]`$, as follows by comparing the two fixed points, moving the contraction term to the left and using continuity of the utility scores.

**Bounds.** Equation (3) gives $`D_0/b\in[0,.01]`$, $`D_1/b\in[.6,.61]`$. At the zero continuation vector either map has norm at most $`2.5b`$ on the price band, since the taste-induced change of the maximum is bounded by the sum of absolute shocks. The fixed point has norm at most $`3b`$. Thus $`a_i,c_i`$ differ from $`(1-i)b,(1-i+t)b`$, respectively, by at most $`.031b`$. The pre-observation expected repayment value lies within $`.032b`$ of $`(1-i+t)b`$.

### 8.1. Before observation

At $`t=.4`$ the repayment value strictly exceeds the default value except in state 1 with inherited debt $`b`$, where it is strictly below. At $`t=.8`$ it is strictly above default everywhere. The corresponding probabilities of next repayment on a positive issue are $`1/2`$ and 1, respectively. Their discounted values reproduce the proposed prices. Positive logit probabilities, optimality, coverage and the finite-market implementation result supply actual books. In particular both public states at zero debt generate positive-probability trades.

For the reverse inclusion take any pure pre-observation Markov equilibrium with a covering finite book. Conditional on a positive sale the final obligation is necessarily $`b`$. Every rank up to $`b`$ therefore has the same price $`.4(d_{01}+d_{11})`$, where $`d_{s1}`$ is the indicator of repayment next period. We must exclude zero. Solving the exclusion equations more sharply gives $`0\le D_0\le .005b`$, $`0\le D_1\le .61b`$. At inherited zero the option to issue zero, using (3), $`\mathbb E\varepsilon_0\ge-M`$ and continuation at least exclusion, gives repayment value at least $`.99b`$. Hence both states strictly repay there. Starting instead at $`b`$, issue zero and use the lower bound just obtained for continuation. This gives at least $`(.0099-.001-.001)b>.005b`$ and forces repayment in state 0. Thus every positive rank costs either .4 or .8. This argument also permits weak ties in the abstract pure pre rule. Only the price set is being counted.

### 8.2. After observation

The government now opens the auction exactly when $`R_i>D_s`$. If it opens, the higher score determines the quantity. A tie between quantities selects zero. Both scores have continuous marginal distributions and their difference has no atoms. The two decision margins are therefore strict almost surely. The expected unit payment by a state $`s`$ government with debt $`ib`$ is

```math
Q_{si}(t)=1-\exp[-\exp\{-\kappa(D_s-a_i)\}-\exp\{-\kappa(D_s-c_i)\}].
```

It is strictly between zero and one, and continuous as a function of the trial price, including the effects on continuation utility.

The conditional probability of selling any positive rank given repayment is

```math
\Pr(Z=b\mid R_i>D_s)
=\frac{\exp(\kappa c_i)}{\exp(\kappa a_i)+\exp(\kappa c_i)}. \tag{4}
```

For a direct derivation use independent unit-rate exponential variables $`Y_j=\exp(-\kappa\varepsilon_j)`$. With $`A=\exp(\kappa(a_i-c_i))`$, issue and repayment require $`Y_0>A Y_1`$ and $`Y_1<\exp(-\kappa(D_s-c_i))=v`$, up to null boundaries. Integrating $`e^{-(1+A)y}`$ from 0 to $`v`$ gives $`(1-e^{-(1+A)v})/(1+A)`$. The numerator is $`Q_{si}`$. Dividing by that positive probability proves (4). The unconditional probability of a sale is the product of (4) and $`Q_{si}`$. This cancellation holds at fixed scores. The scores themselves depend on the value recursion.

For a single bid lot of size $`b`$, every feasible clearing with quantity $`z\in\{0,b\}`$ gives cash $`tz`$. Whenever a given positive rank actually sells, the obligation is $`b`$. The next public state is independent of this sale. The lender's expected unit receipt conditional on that event is $`(Q_{01}+Q_{11})/2`$. Positive execution probability therefore reduces zero profit to

```math
F(t)=.4(Q_{01}(t)+Q_{11}(t))-t=0 .
```

At a root the one-lot construction checks all feasible clearing deviations and every unit's integral zero-profit equation. The use of one lot here and two lot labels in the pre witnesses is a representation of a flat aggregate book. Bidder count is not a primitive of this competitive model.

**Three strict brackets.** With probability at least $`49/50`$, $`|\varepsilon_0|+|\varepsilon_1|<b/20`$, by the first moment bound. In state 0 at inherited $`b`$, $`c_1`$ exceeds $`D_0+b/20`$ throughout the price band. In state 1, both scores before shocks are at least $`b/20`$ below $`D_1`$ for $`t\le.5`$. For $`t\ge.7`$, $`c_1`$ exceeds $`D_1+b/20`$. It follows that

| $`t`$ | Bound on $`F(t)`$ | Sign |
|---:|---|---|
| .3 | $`>.4(.98)-.3`$ | Positive |
| .5 | $`<.4(1+.02)-.5`$ | Negative |
| .7 | $`\ge .4(1.96)-.7`$ | Positive |
| .8 | Both repayment probabilities strictly below one | Negative |

Continuity gives three distinct roots in open disjoint intervals. The last strict inequality uses the unbounded lower support, even when floating point displays .8. No calculation of a one-step response at the pre-observation value is used. The result is an existence statement for positive risk aversion near zero, without an exhaustive classification of post-observation equilibria.

## 9. From assumptions to declarations

Names below omit `OR03.` except where an earlier namespace is indicated. `Full.ContinuousDebt` is abbreviated CD and `Full.Extra` is abbreviated E in this table only.

| Object or quantifier | Formal location | What is checked |
|---|---|---|
| Finite dynamic market | `OR02.Repeated.Markov`, `OR02.SourceEquilibrium`, `OR02.Feasible` | Covered menu, payment and auction rule, measurability, dynamic equations, weak pure decisions |
| Common physical primitives | `OR03Spec.lean`, `FiniteDebt.economy`, `Full.ν`, `Full.eps`, `Full.targetLaw` | Fixed public probability, spending, maturity, costs and pushforward law |
| Positive probabilities | `Full.w_cell`, `Full.w_top`, `Full.w_pos`, `Full.expect_floor` | Every grid quantity, endpoint atom, actual expectation |
| All-grid slope comparison | `FiniteDebt.two_markov`, `Limit.continuum`, `Limit.refining` | Distinct fixed process, only endpoint issues |
| Two positive price profiles | `Full.low_root`, `Full.roots`, `Full.markov_full`, `Full.any_mesh`, `fixed_economy` | No missing root assumption, finite books and values |
| Continuous model | `CD.Equilibrium`, `CD.prefix_best`, `CD.fullMultiplicity`, `CD.defaultGap`, `CD.strictDeviation` | All real ranks, any measurable fill, participation and strict issue choice |
| Limits and receipt errors | `Full.refine_to_continuum`, `CD.Tracks`, `CD.synchronized` | Arbitrary vanishing mesh, realized prices, cash, payoff and one-sided tie |
| Expected cash at an auction that opens | `CD.expect_cash`, `E.Third.expect_cash` | Integration over the uniform part and the atom at the cap |
| Additional threshold | `E.cut_eq`, `E.finite_root`, `E.markov_extra`, `E.continuousThird` | Both states sometimes default, same market and exclusion |
| Three joint outcomes | `E.persistent_three`, `E.Three`, `E.all_refinements` | Uniform gaps, positive initial segment, conditional risks, convergence of selected branches |
| Receipts for T | `E.Transfers.cell_error`, `E.Transfers.pays_approx`, `E.Transfers.cash_approx`, `E.Transfers.realized` | For each triple in `E.Three`, the actual third Markov outcome has cash error at most $`8h`$ at every target |
| Four and five on finite grids | `Full.Aligned.three_aligned`, `Full.Aligned.aligned_family`, `E.four_aligned`, `Full.Five.five_markov` | Direct tie counterexample, explicit family and five distinct risks |
| Menu-size effect | `Raw.Regular`, `Raw.emax_logsum`, `Raw.eventually_repay`, `Raw.large_exists`, `Raw.large_identified`, `raw_fine` | Loss condition, existence versus identification, nonvacuous refinement instance |
| Exclusion and government recursion | `Timing.outside_eq`, `Timing.step_contract`, `Timing.valAt_cont`, `Timing.signs` | New value at every price and timing, strict endpoints |
| Actual pre outcomes | `Timing.ActivePre`, `Timing.safe_always`, `Timing.only_two`, `Timing.PrePrice` | Upper bound at every rank across finite books and actual witnesses from zero |
| Actual post outcomes | `Timing.After`, `Timing.implement`, `Timing.strict_ae`, `Timing.issue_joint`, `Timing.unit_given_repayment` | Clearing, best responses, default timing and conditional execution |
| Same parameters and witnesses | `Timing.SeenBand`, `Timing.information_timing` | $`\forall\kappa>0`$, one explicit $`b`$, $`\exists\eta>0`$, $`\forall\gamma\in[0,\eta)`$, pre price set and three post intervals with actual trades |

## 10. Interpretation

The finite examples in [OR02GridThm.lean](OR02GridThm.lean) allowed primitives to change with the last grid increment. Section 5 keeps all primitives and the law of the physical preference process fixed. Sections 6 and 7 explain two distinct sources of misleading comparisons across grids. Two roots may merge under refinement. Unweighted extra taste draws may change the value of repayment itself. Section 8 treats information as a separate intervention on a fixed finite menu. Its mechanism can already operate when one positive lot is available, so the result does not isolate discriminatory pricing as necessary for multiplicity.

The relevant comparison in [Alves Monteiro and Fourakis, February 2025, §4.2](https://sfourakis.github.io/Discriminatory_Price_Auctions_and_Self_Fulfilling_Crises.pdf#page=14) fixes both continuation objects. Different recursive equilibria in this note generally change them. Neither timing convention is attributed to the paper. Strategic bidding, arbitrary maturities and general normalized independent taste processes lie outside the certified claims.
