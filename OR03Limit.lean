import OR03LimitCommon

/-!
# Exact continuous-debt equilibrium and restriction to arbitrary subsets

One-period debt, no carry-over, permanent exclusion, no expenditure dispersion. Public
and private states are independent fair binary draws, the latter **after** the decision
to repay. The only realisation space for the preference shock is Bool. Thus every
expectation below is a finite sum, also for continuous feasible debt. Bid priority,
marginal prices, quantities and cash use exactly the OR02 book and outcome types.
-/
open OR02 Filter Topology
namespace OR03.Limit
noncomputable section

/-- This includes the whole closed interval, arbitrary finite grids with endpoints, and
    even nonclosed intermediate sets. There is no approximation in the optimality test. -/
structure Admissible (D : Set ℝ) : Prop where
  zero : 0 ∈ D
  ten : 10 ∈ D
  bounds : D ⊆ Set.Icc 0 10

lemma entire : Admissible (Set.Icc 0 10) := ⟨by simp, by simp, Set.Subset.rfl⟩

/-- One-lot stationary Markov candidates independent of the current state in the
    components for which this is convenient. Deviations are unrestricted. -/
structure Plan where
  R : ℝ → ℝ
  A : Fin 2 → ℝ
  d : Fin 2 → ℝ → Bool
  Q : Fin 2 → ℝ → ℝ
  q : Quotes Unit
  issue : Bool → Outcome ℝ Unit

def Plan.V (P : Plan) (s : Fin 2) (b : ℝ) := if P.d s b then P.R b else P.A s

def Plan.future (P : Plan) (b : ℝ) := (P.V 0 b + P.V 1 b) / 2

def Plan.bond (P : Plan) (b : ℝ) := (P.Q 0 b + P.Q 1 b) / 2

def feasible (D : Set ℝ) (q : Quotes Unit) (o : Outcome ℝ Unit) : Prop :=
  o.debt ∈ D ∧ 0 ≤ o.debt ∧ q.bid.Clears o.debt o.sold o.price ∧ ∀ l, o.bought l = 0

def Plan.value (P : Plan) (b : ℝ) (z : Bool) (o : Outcome ℝ Unit) : ℝ :=
  20 - b + cash P.q o + 1/2 * P.future o.debt + shock z o.debt

def Plan.sale (P : Plan) (t : ℝ) : ℝ :=
  ((if t ≤ (P.issue true).debt then 1 else 0) +
   (if t ≤ (P.issue false).debt then 1 else 0)) / 2

def Plan.receipts (P : Plan) (t : ℝ) : ℝ :=
  ((if t ≤ (P.issue true).debt then P.bond (P.issue true).debt else 0) +
   (if t ≤ (P.issue false).debt then P.bond (P.issue false).debt else 0)) / 2

/-- The equilibrium conditions, with repayment at a default tie. No ask side is
    needed (fully maturing debt with nonnegative new debt), and none is submitted.
    Measurability of all private-state events is automatic on the two-point space. -/
structure Equilibrium (D : Set ℝ) (P : Plan) : Prop where
  covers : ∀ b ∈ D, b ≤ P.q.bid.total
  noAsk : P.q.ask.total = 0
  clears : ∀ z, feasible D P.q (P.issue z)
  consumption : ∀ b ∈ D, ∀ o, feasible D P.q o → 0 < 20 - b + cash P.q o
  optimal : ∀ b ∈ D, ∀ z o, feasible D P.q o → P.value b z o ≤ P.value b z (P.issue z)
  zeroProfit : ∀ t c, P.q.bid.IsPriceAt t c → c * P.sale t = 4/5 * P.receipts t
  repay : ∀ b ∈ D, P.R b = (P.value b true (P.issue true) + P.value b false (P.issue false))/2
  exclusion : ∀ s, P.A s = 20 - cost s + 1/2 * ((P.A 0 + P.A 1)/2)
  decision : ∀ s b, b ∈ D → (P.d s b = true ↔ P.A s ≤ P.R b)
  maturity : ∀ s b, b ∈ D → P.Q s b = if P.d s b then 1 else 0

def x (z : Bool) : ℝ := if z then 10 else 0

def outcome (high : Bool) (b : ℝ) : Outcome ℝ Unit :=
  ⟨b, fun _ => b, fun _ => 0, price high⟩

def candidate (high : Bool) : Plan where
  R := vr high
  A := vd
  d := repays high
  Q s b := if repays high s b then 1 else 0
  q := book high
  issue z := outcome high (x z)

variable {D : Set ℝ}

lemma clears (high : Bool) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 10) :
    (book high).bid.Clears b (fun _ => b) (price high) := by
  exact ⟨⟨fun _ => hb.1, fun _ => hb.2, by simp,
    fun _ h => absurd h (lt_irrefl _), fun _ h => absurd h (lt_irrefl _)⟩,
    fun h => ⟨(), rfl, h⟩⟩

lemma quoted (high : Bool) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 10) :
    (candidate high).q.bid.IsPriceAt t (price high) :=
  (clears high ⟨ht.1.le, ht.2⟩).priceAt ht.1

lemma pays (high : Bool) {o : Outcome ℝ Unit} (ho : feasible D (book high) o) :
    cash (book high) o = price high * o.debt := by
  have hs : o.sold () = o.debt := by simpa using ho.2.2.1.sum_eq
  simp [cash, book, hs]

lemma future_ev (high : Bool) (b : ℝ) : (candidate high).future b = ev high b := by
  simp only [Plan.future, Plan.V, candidate, ev]
  ring_nf
  rfl

lemma total_value (high : Bool) (b : ℝ) (z : Bool) {o : Outcome ℝ Unit}
    (ho : feasible D (book high) o) :
    (candidate high).value b z o = 20 - b + (gain high o.debt + shock z o.debt) := by
  unfold Plan.value gain
  rw [future_ev]
  change 20 - b + cash (book high) o + _ + _ = _
  rw [pays high ho]
  ring

lemma chosen (hD : Admissible D) (high z : Bool) :
    feasible D (book high) ((candidate high).issue z) := by
  have h : x z ∈ D := by cases z; exact hD.zero; exact hD.ten
  exact ⟨h, (hD.bounds h).1, clears high (hD.bounds h), fun _ => rfl⟩

/-- Strict for every deviation that changes the quantity, including deviations
    to uncountably many interior amounts when D is the entire interval. -/
lemma uniqueAmount (hD : Admissible D) (high : Bool) (b : ℝ) (z : Bool)
    {o : Outcome ℝ Unit} (ho : feasible D (book high) o) (hne : o.debt ≠ x z) :
    (candidate high).value b z o < (candidate high).value b z ((candidate high).issue z) := by
  rw [total_value high b z ho, total_value high b z (chosen hD high z)]
  apply add_lt_add_right
  have hb := hD.bounds ho.1
  cases z
  · exact uniqueLo high (lt_of_le_of_ne hb.1 (Ne.symm hne)) hb.2
  · exact uniqueHi high hb.1 (lt_of_le_of_ne hb.2 hne)

lemma real_trade (high : Bool) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 10) :
    (candidate high).sale t = 1/2 ∧
    (candidate high).receipts t = (candidate high).bond 10 / 2 := by
  simp [Plan.sale, Plan.receipts, candidate, outcome, x, ht.2, not_le.mpr ht.1]

lemma priced (high : Bool) : price high = 4/5 * (candidate high).bond 10 := by
  cases high <;> norm_num [price, Plan.bond, candidate, repays, vr, k, vd]

/-- A single pair of plans works simultaneously, with literally the same values,
    quotes and policies, on every debt set in this class. -/
theorem exactEquilibrium (hD : Admissible D) (high : Bool) :
    Equilibrium D (candidate high) := by
  refine ⟨fun b hb => ?_, by simp [candidate, book, Book.total], chosen hD high,
    fun b hb o ho => ?_, fun b _ z o ho => ?_, fun t c hc => ?_, fun b _ => ?_,
    fun s => ?_, fun s b _ => ?_, fun _ _ _ => rfl⟩
  · simpa [candidate, book, Book.total] using (hD.bounds hb).2
  · change 0 < 20 - b + cash (book high) o
    rw [pays high ho]
    have hp : 0 ≤ price high := by cases high <;> norm_num [price]
    linarith [(hD.bounds hb).2, mul_nonneg hp ho.2.1]
  · by_cases h : o.debt = x z
    · rw [total_value high b z ho, total_value high b z (chosen hD high z), h]
      exact le_rfl
    · exact (uniqueAmount hD high b z ho h).le
  · have ht : t ∈ Set.Ioc (0 : ℝ) 10 := by
      refine ⟨(Book.above_nonneg _).trans_lt hc.1, ?_⟩
      have h := hc.2.trans (Book.atLeast_le_total _)
      simpa [candidate, book, Book.total] using h
    obtain ⟨hs, hr⟩ := real_trade high ht
    rw [hc.unique (quoted high ht), hs, hr, priced]
    ring
  · rw [total_value high b true (chosen hD high true), total_value high b false (chosen hD high false)]
    change k high - b = (20 - b + (gain high 10 + shock true 10) +
      (20 - b + (gain high 0 + shock false 0))) / 2
    linarith [bellEq high]
  · fin_cases s <;> norm_num [candidate, vd, cost]
  · simp [candidate, repays]

theorem continuum (high : Bool) :
    Equilibrium (Set.Icc 0 10) (candidate high) := exactEquilibrium entire high

/-- At zero inherited debt both states repay, so this is an active auction. The
    trade probability is positive and the price wedge is uniform over all units. -/
theorem separated (hD : Admissible D) :
    Equilibrium D (candidate true) ∧ Equilibrium D (candidate false) ∧
    (∀ high s, (candidate high).d s 0 = true) ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 10,
      (candidate true).sale t = 1/2 ∧ (candidate false).sale t = 1/2 ∧
      (candidate true).q.bid.IsPriceAt t (4/5) ∧
      (candidate false).q.bid.IsPriceAt t (2/5) := by
  refine ⟨exactEquilibrium hD true, exactEquilibrium hD false, ?_, fun t ht =>
    ⟨(real_trade true ht).1, (real_trade false ht).1, quoted true ht, quoted false ht⟩⟩
  intro high s
  cases high <;> fin_cases s <;> norm_num [candidate, repays, vr, k, vd]

end
end OR03.Limit
