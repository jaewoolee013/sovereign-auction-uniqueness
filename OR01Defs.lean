import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# O-R01, definitions

Alves Monteiro and Fourakis, "Discriminatory Price Auctions and Self-Fulfilling Crises"
(14 February 2025), Sections 3 and 4.2.

One auction: the public state `s` and the debt `b0` due today are fixed, and so are the
continuation values `V` and `Q`.  The debt grid is finite and strictly increasing.
-/

open Finset

namespace OR01

/-- Primitives of one discriminatory price auction. `ι` indexes the debt grid, `X` the private
state of the government, `S` tomorrow's public state. -/
structure Economy (ι X S : Type*) [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] where
  /-- debt grid `b_1 < ... < b_N` -/
  debt : ι → ℝ
  debt_mono : StrictMono debt
  /-- debt service due today, `b` in the paper -/
  b0 : ℝ
  /-- maturity parameter; the residual debt is `(1 - lam) * b0` -/
  lam : ℝ
  /-- endowment `y(s)` -/
  y : ℝ
  /-- public spending `g(s, x)` -/
  g : X → ℝ
  /-- law of the private state -/
  μ : X → ℝ
  μ_pos : ∀ x, 0 < μ x
  μ_sum : ∑ x, μ x = 1
  /-- discount factor of the government -/
  β : ℝ
  /-- discount factor of the lenders -/
  δ : ℝ
  δ_pos : 0 < δ
  /-- law of tomorrow's public state given today's -/
  prS : S → ℝ
  prS_nonneg : ∀ s, 0 ≤ prS s
  prS_sum : ∑ s, prS s = 1
  /-- continuation value of the government -/
  V : S → ι → ℝ
  /-- continuation value of one unit of debt for the lenders -/
  Q : S → ι → ℝ

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

namespace Economy

variable (E : Economy ι X S)

/-- Debt that is still outstanding if the government neither issues nor buys back. -/
def resid : ℝ := (1 - E.lam) * E.b0

/-- `E[V(s', b_j) | s]` -/
def EV (j : ι) : ℝ := ∑ s, E.prS s * E.V s j

/-- `E[Q(s', b_j) | s]` -/
def EQ (j : ι) : ℝ := ∑ s, E.prS s * E.Q s j

/-- Final debt choices at which the bid for increment `k` is executed. For `b_k` at or above the
residual debt these are the choices `b' ≥ b_k` (issuance), otherwise `b' ≤ b_k` (buyback). -/
noncomputable def accept (k : ι) : Finset ι :=
  if E.resid ≤ E.debt k then univ.filter (fun j => k ≤ j) else univ.filter (fun j => j ≤ k)

/-- Signed size of increment `k`: from the neighbouring grid point on the side of the residual
debt, or from the residual debt itself if that is closer. Positive for issuance, negative for
buybacks. -/
noncomputable def inc (k : ι) : ℝ :=
  if E.resid ≤ E.debt k then E.debt k - (univ.filter (fun j => j < k)).fold max E.resid E.debt
  else E.debt k - (univ.filter (fun j => k < j)).fold min E.resid E.debt

/-- Auction revenue under pay-as-bid when the final debt is `b_j`: every executed increment is
paid at its own bid. -/
noncomputable def revenue (p : ι → ℝ) (j : ι) : ℝ :=
  ∑ k ∈ univ.filter (fun k => j ∈ E.accept k), p k * E.inc k

/-- Consumption, from the budget constraint. -/
noncomputable def cons (p : ι → ℝ) (x : X) (j : ι) : ℝ :=
  E.y - E.g x - E.b0 + E.revenue p j

/-- Fundamental value of choice `j`, net of current preference shocks. -/
noncomputable def val (u : ℝ → ℝ) (p : ι → ℝ) (x : X) (j : ι) : ℝ :=
  u (E.cons p x j) + E.β * E.EV j

end Economy

/-- A choice law sends fundamental values to choice probabilities. It summarises the preference
shocks: `P v j` is the probability that `j` maximises value plus shock. -/
abbrev ChoiceLaw (ι : Type*) := (ι → ℝ) → ι → ℝ

/-- The assumption of Section 4.2 of the paper: the likelihood ratio of any two choices is
`f (V_i - V_j)` with `f` strictly increasing. -/
structure RatioLaw [Fintype ι] (P : ChoiceLaw ι) (f : ℝ → ℝ) : Prop where
  pos : ∀ v j, 0 < P v j
  sum_one : ∀ v, ∑ j, P v j = 1
  ratio : ∀ v i j, P v i / P v j = f (v i - v j)
  mono : StrictMono f

/-- Logit choice probabilities, inverse noise scale `κ = 1 / σ`. -/
noncomputable def logit (κ : ℝ) : ChoiceLaw ι :=
  fun v j => Real.exp (κ * v j) / ∑ i, Real.exp (κ * v i)

/-- Definition 1 of the paper (Conditional EG Equilibrium) for the discriminatory price protocol:
bids `p` and a policy `π` (probability of each final debt level in each private state) such that
the policy is the government's optimal behaviour given the bids, and every bid earns zero expected
profit conditional on being executed. Market clearing is built into `revenue`. -/
structure IsEquilibrium (E : Economy ι X S) (P : ChoiceLaw ι) (u : ℝ → ℝ)
    (p : ι → ℝ) (π : X → ι → ℝ) : Prop where
  policy : ∀ x j, π x j = P (E.val u p x) j
  zero_profit : ∀ k,
    p k * (∑ x, E.μ x * ∑ j ∈ E.accept k, π x j) =
      E.δ * ∑ x, E.μ x * ∑ j ∈ E.accept k, π x j * E.EQ j

/-- At least three equilibria with pairwise different bids. -/
def ThreeEquilibria {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]
    (E : Economy ι X S) (P : ChoiceLaw ι) (u : ℝ → ℝ) : Prop :=
  ∃ e₁ e₂ e₃ : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E P u e₁.1 e₁.2 ∧ IsEquilibrium E P u e₂.1 e₂.2 ∧
    IsEquilibrium E P u e₃.1 e₃.2 ∧ e₁.1 ≠ e₂.1 ∧ e₂.1 ≠ e₃.1 ∧ e₁.1 ≠ e₃.1

end OR01
