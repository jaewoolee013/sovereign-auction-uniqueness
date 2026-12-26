import OR02Book
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# O-R02, equilibrium of the auction as the paper describes it

Section 3 of the paper: investors submit price and quantity pairs; after its private state and its
preference shock are realised the government chooses a debt level, how much of every bid to accept
and the marginal price, subject to accepting bids from the highest price down; accepted bids pay
their own price. In equilibrium the choice is optimal for every realisation, the auction clears,
and the bid for every unit earns zero expected profit conditional on that unit being accepted.

`SourceEquilibrium` states this for arbitrary finite bid books. It mentions neither the increments
of the debt grid nor choice probabilities. Buybacks use a second book of sell offers that is
cleared from the lowest price up.
-/

open Finset MeasureTheory

namespace OR02

open OR01

/-- Bids to buy new debt, and offers to sell outstanding debt back. -/
structure Quotes (L : Type*) where
  bid : Book L
  ask : Book L

/-- What the government decides at the auction. -/
structure Outcome (ι L : Type*) where
  /-- final debt level -/
  debt : ι
  /-- accepted part of every bid -/
  sold : L → ℝ
  /-- accepted part of every sell offer -/
  bought : L → ℝ
  /-- marginal price -/
  price : ℝ

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

/-- The auction clears at `o`: the quantity sold is the change of debt, bids are accepted from the
highest price down and `o.price` is the lowest accepted price. For a buyback, offers are accepted
from the lowest price up and `o.price` is the highest accepted price. -/
def Feasible (E : Economy ι X S) (q : Quotes L) (o : Outcome ι L) : Prop :=
  (E.resid ≤ E.debt o.debt ∧ q.bid.Clears (E.debt o.debt - E.resid) o.sold o.price ∧
      ∀ l, o.bought l = 0) ∨
    (E.debt o.debt < E.resid ∧ q.ask.neg.Clears (E.resid - E.debt o.debt) o.bought (-o.price) ∧
      ∀ l, o.sold l = 0)

/-- Net receipts: accepted bids pay their own price, accepted offers are paid their own price. -/
noncomputable def cash (q : Quotes L) (o : Outcome ι L) : ℝ :=
  ∑ l, q.bid.price l * o.sold l - ∑ l, q.ask.price l * o.bought l

/-- Payoff in private state `x` with preference shocks `ε`. -/
noncomputable def payoff (E : Economy ι X S) (u : ℝ → ℝ) (q : Quotes L) (x : X) (ε : ι → ℝ)
    (o : Outcome ι L) : ℝ :=
  u (E.y - E.g x - E.b0 + cash q o) + E.β * E.EV o.debt + ε o.debt

/-- Equilibrium of the auction. `M` is the law of the preference shocks, `o x ε` the decision of
the government. -/
structure SourceEquilibrium (E : Economy ι X S) (M : Measure (ι → ℝ)) (u : ℝ → ℝ) (q : Quotes L)
    (o : X → (ι → ℝ) → Outcome ι L) : Prop where
  /-- every unit that the grid allows is bid for -/
  covers_bid : ∀ j, E.debt j - E.resid ≤ q.bid.total
  covers_ask : ∀ j, E.resid - E.debt j ≤ q.ask.total
  measurable : ∀ x j, MeasurableSet {ε | (o x ε).debt = j}
  /-- market clearing with price priority -/
  clears : ∀ x ε, Feasible E q (o x ε)
  /-- the decision is optimal after the shocks are known -/
  optimal : ∀ x ε o', Feasible E q o' → payoff E u q x ε o' ≤ payoff E u q x ε (o x ε)
  /-- the bid `c` for the `i`-th unit earns zero expected profit given that the unit is sold -/
  bid_profit : ∀ i c, q.bid.IsPriceAt i c →
    c * ∑ x, E.μ x * M.real {ε | i ≤ E.debt (o x ε).debt - E.resid} =
      E.δ * ∑ x, E.μ x * ∫ ε in {ε | i ≤ E.debt (o x ε).debt - E.resid}, E.EQ (o x ε).debt ∂M
  /-- the same for the `i`-th unit that investors offer to sell back -/
  ask_profit : ∀ i c, q.ask.neg.IsPriceAt i (-c) →
    c * ∑ x, E.μ x * M.real {ε | i ≤ E.resid - E.debt (o x ε).debt} =
      E.δ * ∑ x, E.μ x * ∫ ε in {ε | i ≤ E.resid - E.debt (o x ε).debt}, E.EQ (o x ε).debt ∂M

/-- Probability of every debt level in every private state. -/
noncomputable def law (M : Measure (ι → ℝ)) (o : X → (ι → ℝ) → Outcome ι L) (x : X) (j : ι) : ℝ :=
  M.real {ε | (o x ε).debt = j}

/-! ### The choice law of a shock distribution -/

/-- Probability that `j` maximises value plus shock, for any finite set of alternatives. -/
noncomputable def choiceLaw (M : Measure (ι → ℝ)) : ChoiceLaw ι :=
  fun v j => M.real {ε | ∀ i, v i + ε i ≤ v j + ε j}

lemma choiceLaw_fin3 (M : Measure (Fin 3 → ℝ)) : choiceLaw M = arum M := rfl

/-- Two alternatives are tied with probability zero. -/
def NoTies (M : Measure (ι → ℝ)) : Prop := ∀ i j, i ≠ j → ∀ c : ℝ, M {ε | ε i - ε j = c} = 0

omit [LinearOrder ι] in
lemma measurableSet_best (v : ι → ℝ) (j : ι) :
    MeasurableSet {ε : ι → ℝ | ∀ i, v i + ε i ≤ v j + ε j} := by
  have : {ε : ι → ℝ | ∀ i, v i + ε i ≤ v j + ε j} = ⋂ i, {ε | v i + ε i ≤ v j + ε j} := by
    ext; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)

/-- Without ties every selection of a maximiser has the choice probabilities of `choiceLaw`. -/
lemma real_eq_choiceLaw {M : Measure (ι → ℝ)} (hties : NoTies M) (v : ι → ℝ) (J : (ι → ℝ) → ι)
    (hJ : ∀ ε i, v i + ε i ≤ v (J ε) + ε (J ε)) (j : ι) :
    M.real {ε | J ε = j} = choiceLaw M v j := by
  unfold choiceLaw
  rw [measureReal_def, measureReal_def]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  have hnull : ∀ᵐ ε ∂M, ∀ i, i ≠ j → v i + ε i ≠ v j + ε j := by
    rw [ae_all_iff]
    intro i
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hties i j h (v j - v i))] with ε hε _ heq
      exact hε (show ε i - ε j = v j - v i by linarith)
  filter_upwards [hnull] with ε hε
  constructor
  · intro h i
    have h' : J ε = j := h
    rw [← h']; exact hJ ε i
  · intro h
    by_contra hne
    exact hε _ hne (le_antisymm (h (J ε)) (hJ ε j))

/-- A measurable selection of a maximiser. -/
lemma exists_best [Nonempty ι] (v : ι → ℝ) : ∃ J : (ι → ℝ) → ι,
    (∀ ε i, v i + ε i ≤ v (J ε) + ε (J ε)) ∧ ∀ j, MeasurableSet {ε | J ε = j} := by
  classical
  have hne : ∀ ε : ι → ℝ, (univ.filter fun j => ∀ i, v i + ε i ≤ v j + ε j).Nonempty := fun ε => by
    obtain ⟨j, hj⟩ := Finite.exists_max fun k => v k + ε k
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  refine ⟨fun ε => (univ.filter fun j => ∀ i, v i + ε i ≤ v j + ε j).min' (hne ε),
    fun ε => (mem_filter.1 (min'_mem _ (hne ε))).2, fun j => ?_⟩
  have : {ε : ι → ℝ | (univ.filter fun j => ∀ i, v i + ε i ≤ v j + ε j).min' (hne ε) = j}
      = {ε | ∀ i, v i + ε i ≤ v j + ε j} \ ⋃ k ∈ univ.filter (fun k => k < j),
          {ε | ∀ i, v i + ε i ≤ v k + ε k} := by
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, mem_filter, mem_univ, true_and,
      exists_prop, not_exists, not_and]
    constructor
    · intro h
      refine ⟨by rw [← h]; exact (mem_filter.1 (min'_mem _ (hne ε))).2, fun k hk hk' => ?_⟩
      have := min'_le (univ.filter fun j => ∀ i, v i + ε i ≤ v j + ε j) k
        (mem_filter.2 ⟨mem_univ _, hk'⟩)
      rw [h] at this
      exact absurd hk (not_lt.2 this)
    · rintro ⟨h1, h2⟩
      refine le_antisymm (min'_le _ _ (mem_filter.2 ⟨mem_univ _, h1⟩)) ?_
      by_contra hlt
      exact h2 _ (not_le.1 hlt) (mem_filter.1 (min'_mem _ (hne ε))).2
  rw [this]
  exact (measurableSet_best v j).diff (Finset.measurableSet_biUnion _ fun k _ => measurableSet_best v k)

omit [Fintype ι] [LinearOrder ι] in
lemma real_mem (M : Measure (ι → ℝ)) [IsFiniteMeasure M] (J : (ι → ℝ) → ι)
    (hm : ∀ j, MeasurableSet {ε | J ε = j}) (A : Finset ι) :
    M.real {ε | J ε ∈ A} = ∑ j ∈ A, M.real {ε | J ε = j} := by
  classical
  have : {ε | J ε ∈ A} = ⋃ j ∈ A, {ε | J ε = j} := by ext; simp
  rw [this, measureReal_biUnion_finset _ fun j _ => hm j]
  intro i _ j _ hij
  exact Set.disjoint_left.2 fun ε h1 h2 => hij (h1.symm.trans h2)

omit [Fintype ι] [LinearOrder ι] in
lemma integral_mem (M : Measure (ι → ℝ)) [IsFiniteMeasure M] (J : (ι → ℝ) → ι)
    (hm : ∀ j, MeasurableSet {ε | J ε = j}) (h : ι → ℝ) (A : Finset ι) :
    ∫ ε in {ε | J ε ∈ A}, h (J ε) ∂M = ∑ j ∈ A, M.real {ε | J ε = j} * h j := by
  classical
  have e0 : {ε | J ε ∈ A} = ⋃ j ∈ A, {ε | J ε = j} := by ext; simp
  have e1 : ∀ j, Set.EqOn (fun ε => h (J ε)) (fun _ => h j) {ε | J ε = j} := fun j ε hε => by
    have : J ε = j := hε
    simp only [this]
  rw [e0, integral_biUnion_finset _ (fun j _ => hm j)]
  · refine sum_congr rfl fun j _ => ?_
    rw [setIntegral_congr_fun (hm j) (e1 j), setIntegral_const, smul_eq_mul]
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun ε h1 h2 => hij (h1.symm.trans h2)
  · intro j _
    exact (integrableOn_const (C := h j)).congr_fun (e1 j).symm (hm j)

end OR02
