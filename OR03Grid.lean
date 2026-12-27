import OR02Grid
import OR03LimitCommon

/-!
# Fixed primitives, arbitrary finite debt menu

The same two affine shock functions are sampled on every grid.
Optimality is verified for *all* vectors in the ambient shock space,
via a measurable selector. The two vectors in the support induce strict
choices, delta pricing and the stated Bellman values.
-/
open MeasureTheory Finset OR01 OR02
open scoped ENNReal

namespace OR03.FiniteDebt
noncomputable section

variable {n : ℕ}

/-- The restriction of one common probability law on affine shocks. -/
def vec (B : Fin (n + 2) → ℝ) (pos : Bool) (j : Fin (n + 2)) : ℝ := shock pos (B j)

def shockLaw (B : Fin (n + 2) → ℝ) : Measure (Fin (n + 2) → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (vec B true) + Measure.dirac (vec B false))

instance shockProb (B : Fin (n + 2) → ℝ) : IsProbabilityMeasure (shockLaw B) where
  measure_univ := by
    simp only [shockLaw, smul_apply, add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

lemma mean_two (B : Fin (n + 2) → ℝ) (f : (Fin (n + 2) → ℝ) → ℝ) :
    ∫ ε, f ε ∂shockLaw B = (f (vec B true) + f (vec B false))/2 := by
  unfold shockLaw
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by finiteness))
    (integrable_dirac (by finiteness)), integral_dirac, integral_dirac]
  norm_num [smul_eq_mul]
  ring

lemma mass_plus (B : Fin (n + 2) → ℝ) {U : Set (Fin (n + 2) → ℝ)} (hp : vec B true ∈ U) (hm : vec B false ∉ U) :
    (shockLaw B).real U = 1/2 := by
  rw [measureReal_def, shockLaw, smul_apply, add_apply,
      Measure.dirac_apply, Measure.dirac_apply, Set.indicator_of_mem hp, Set.indicator_of_notMem hm]
  norm_num [smul_eq_mul]

lemma mean_plus (B : Fin (n + 2) → ℝ) {U : Set (Fin (n + 2) → ℝ)} (hp : vec B true ∈ U) (hm : vec B false ∉ U)
    (f : (Fin (n + 2) → ℝ) → ℝ) : ∫ ε in U, f ε ∂shockLaw B = f (vec B true)/2 := by
  classical
  rw [shockLaw, Measure.restrict_smul, Measure.restrict_add, restrict_dirac, restrict_dirac,
      ite_eq_left hp, ite_eq_right hm, add_zero, integral_smul_measure, integral_dirac]
  norm_num [smul_eq_mul]
  ring

def economy (B : Fin (n + 2) → ℝ) (hB : StrictMono B) : Repeated (Fin (n + 2)) Unit (Fin 2) :=
  grid B hB (1/2) (4/5) 20 (1/2) (by norm_num) (by norm_num) (by norm_num)

def repayValue (B : Fin (n + 2) → ℝ) (high : Bool) (_ : Fin 2) (i : Fin (n + 2)) : ℝ := vr high (B i)
def decision (B : Fin (n + 2) → ℝ) (high : Bool) (s : Fin 2) (i : Fin (n + 2)) : Bool := repays high s (B i)

def auction (B : Fin (n + 2) → ℝ) (hB : StrictMono B) (high : Bool) (s : Fin 2) (i : Fin (n + 2)) :=
  (economy B hB).stage (Repeated.cont (repayValue B high) vd (decision B high))
    (gbond (decision B high)) s i

lemma quote (high : Bool) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 10) :
    (book high).bid.IsPriceAt t (price high) := by
  simpa [Book.IsPriceAt, Book.above, Book.atLeast, book] using And.intro ht ht'

lemma ask_none (high : Bool) (t c : ℝ) (h : (book high).ask.neg.IsPriceAt t c) : False := by
  have h₀ := (Book.above_nonneg _).trans_lt h.1
  have h₁ := h.2.trans (Book.atLeast_le_total _)
  simp [Book.total, Book.neg, book] at h₁
  exact (not_lt.mpr h₁) h₀

lemma quote_bounds (high : Bool) {t c : ℝ} (h : (book high).bid.IsPriceAt t c) :
    0 < t ∧ t ≤ 10 ∧ c = price high := by
  have h₀ := (Book.above_nonneg _).trans_lt h.1
  have h₁ := h.2.trans (Book.atLeast_le_total _)
  simp [Book.total, book] at h₁
  exact ⟨h₀, h₁, h.unique (quote high h₀ h₁)⟩

variable {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n + 1)) = 10)
  (high : Bool) (s : Fin 2) (i : Fin (n + 2))

lemma residue : (auction B hB high s i).resid = 0 := by
  unfold auction economy
  rw [grid_resid]

include hB h0 in
lemma bounds_zero (j : Fin (n + 2)) : 0 ≤ B j := h0 ▸ hB.monotone (Fin.zero_le j)

include hB hT in
lemma bounds_ten (j : Fin (n + 2)) : B j ≤ 10 := hT ▸ hB.monotone (Fin.le_last _)

lemma ev_eq (j : Fin (n + 2)) : (auction B hB high s i).EV j = ev high (B j) := by
  unfold auction economy
  rw [grid_EV]
  rfl

include hT in
lemma bond_top :
    4/5 * (auction B hB high s i).EQ (Fin.last (n + 1)) = price high := by
  unfold auction economy
  rw [grid_EQ]
  simp only [gbond, decision, hT]
  cases high <;> norm_num [repays, vd, vr, k, price]

include h0 in
lemma cash_eq {o : Outcome (Fin (n + 2)) Unit} (ho : Feasible (auction B hB high s i) (book high) o) :
    cash (book high) o = price high * B o.debt := by
  rcases ho with ⟨_, h, _⟩ | ⟨h, _⟩
  · have eq := h.sum_eq
    rw [residue, sub_zero, univ_unique, sum_singleton] at eq
    change o.sold default = B o.debt at eq
    simp only [cash, book, univ_unique, sum_singleton, eq, zero_mul, sub_zero]
  · rw [residue] at h
    exact absurd h (not_lt.mpr (bounds_zero hB h0 _))

include h0 in
lemma payoff_eq (ε : Fin (n + 2) → ℝ) {o : Outcome (Fin (n + 2)) Unit}
    (ho : Feasible (auction B hB high s i) (book high) o) :
    payoff (auction B hB high s i) id (book high) () ε o =
      20 - B i + (gain high (B o.debt) + ε o.debt) := by
  unfold payoff
  rw [cash_eq hB h0 high s i ho, ev_eq]
  change 20 - 0 - B i + price high * B o.debt + 1/2 * ev high (B o.debt) + ε o.debt = _
  unfold gain
  ring

/-- The policy's economically relevant support. -/
structure Support (B : Fin (n + 2) → ℝ)
    (o : Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) Unit) : Prop where
  top : (o () (vec B true)).debt = Fin.last (n + 1)
  bot : (o () (vec B false)).debt = 0

include h0 hT in
lemma sold_half {o : Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) Unit}
    (ho : Support B o) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 10) :
    (shockLaw B).real {ε | t ≤ B (o () ε).debt} = 1/2 := by
  apply mass_plus
  · simpa only [Set.mem_ofPred_eq, ho.top, hT] using ht'
  · simpa only [Set.mem_ofPred_eq, ho.bot, h0] using not_le.mpr ht

include h0 hT in
lemma bid_zero_profit {o : Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) Unit}
    (ho : Support B o) (t c : ℝ) (hq : (book high).bid.IsPriceAt t c) :
    c * ∑ x, (auction B hB high s i).μ x *
      (shockLaw B).real {ε | t ≤ (auction B hB high s i).debt (o x ε).debt -
        (auction B hB high s i).resid} =
    (auction B hB high s i).δ * ∑ x, (auction B hB high s i).μ x *
      ∫ ε in {ε | t ≤ (auction B hB high s i).debt (o x ε).debt - (auction B hB high s i).resid},
        (auction B hB high s i).EQ (o x ε).debt ∂shockLaw B := by
  obtain ⟨ht, ht', he⟩ := quote_bounds high hq
  subst c
  simp only [univ_unique, sum_singleton, residue, sub_zero]
  change price high * (1 * (shockLaw B).real {ε | t ≤ B (o () ε).debt}) =
    (4/5) * (1 * ∫ ε in {ε | t ≤ B (o () ε).debt}, (auction B hB high s i).EQ (o () ε).debt ∂shockLaw B)
  have hp : vec B true ∈ {ε | t ≤ B (o () ε).debt} := by
    simpa only [Set.mem_ofPred_eq, ho.top, hT] using ht'
  have hm : vec B false ∉ {ε | t ≤ B (o () ε).debt} := by
    simpa only [Set.mem_ofPred_eq, ho.bot, h0] using not_le.mpr ht
  rw [mass_plus B hp hm, mean_plus B hp hm, ho.top, ← bond_top hB hT high s i]
  ring

include h0 hT in
lemma source :
    ∃ o, SourceEquilibrium (auction B hB high s i) (shockLaw B) id (book high) o ∧ Support B o := by
  have hb : ∀ j, (auction B hB high s i).debt j - (auction B hB high s i).resid ≤
      (book high).bid.total := by
    intro j
    rw [residue, sub_zero]
    change B j ≤ _
    simpa [Book.total, book] using bounds_ten hB hT j
  have ha : ∀ j, (auction B hB high s i).resid - (auction B hB high s i).debt j ≤
      (book high).ask.total := by
    intro j
    rw [residue]
    change 0 - B j ≤ _
    simpa [Book.total, book] using bounds_zero hB h0 j
  choose f hf hfd using (fun j => exists_feasible hb ha j)
  obtain ⟨J, hJ, hm⟩ := exists_best (fun j => gain high (B j))
  let o := fun (_ : Unit) (ε : Fin (n + 2) → ℝ) => f (J ε)
  have he : ∀ ε, (o () ε).debt = J ε := fun ε => hfd _
  have hs : Support B o := by
    constructor
    · rw [he]
      have hp := hJ (vec B true) (Fin.last (n+1))
      simp only [vec, hT] at hp
      apply hB.injective
      rw [hT]
      exact le_antisymm (bounds_ten hB hT _) (not_lt.1 fun hlt =>
        not_lt.2 hp (uniqueHi high (bounds_zero hB h0 _) hlt))
    · rw [he]
      have hp := hJ (vec B false) 0
      simp only [vec, h0] at hp
      apply hB.injective
      rw [h0]
      exact le_antisymm (not_lt.1 fun hlt =>
        not_lt.2 hp (uniqueLo high hlt (bounds_ten hB hT _))) (bounds_zero hB h0 _)
  refine ⟨o, ⟨hb, ha, ?_, fun _ ε => hf (J ε), ?_, bid_zero_profit hB h0 hT high s i hs,
    fun t c hc => (ask_none high t (-c) hc).elim⟩, hs⟩
  · intro x j
    cases x
    simp only [he]
    exact hm j
  · intro x ε o' ho'
    cases x
    rw [payoff_eq hB h0 high s i ε ho', payoff_eq hB h0 high s i ε (hf (J ε))]
    rw [hfd]
    exact add_le_add le_rfl (hJ ε o'.debt)

include h0 hT in
lemma repay_eq {o : Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) Unit}
    (he : SourceEquilibrium (auction B hB high s i) (shockLaw B) id (book high) o)
    (hs : Support B o) :
    repayValue B high s i =
      ∑ x, (economy B hB).μ s x *
        ∫ ε, payoff (auction B hB high s i) id (book high) x ε (o x ε) ∂shockLaw B := by
  rw [univ_unique, sum_singleton, mean_two]
  change vr high (B i) = 1 * ((payoff _ _ _ () _ _ + payoff _ _ _ () _ _)/2)
  rw [payoff_eq hB h0 high s i _ (he.clears () _), payoff_eq hB h0 high s i _ (he.clears () _),
    hs.top, hs.bot]
  simp only [vec, hT, h0, vr, bellEq high]
  ring

include h0 hT in
/-- A fixed set of primitives for every finite menu. All variables follow the original
    Markov structure, including government optimality off the support of the shock law. -/
theorem markov :
    ∃ o, (economy B hB).Markov cost (shockLaw B) id (repayValue B high) vd
        (decision B high) (gbond (decision B high)) (fun _ _ => book high) o ∧
      ∀ s i, Support B (o s i) := by
  choose o he hs using source hB h0 hT high
  refine ⟨o, ⟨he, fun s i => repay_eq hB h0 hT high s i (he s i) (hs s i), ?_, ?_, ?_⟩, hs⟩
  · intro s
    fin_cases s <;> norm_num [economy, grid, vd, cost, Fin.sum_univ_two]
  · intro s i
    simp only [decision, repays, repayValue, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun h => h, fun h => (not_le.1 h).le⟩
  · intro s i
    change gbond (decision B high) s i =
      if decision B high s i then 1 + (1 - (1 : ℝ)) * _ else 0
    simp [gbond]

def Verified (B : Fin (n + 2) → ℝ) (hB : StrictMono B) (high : Bool) : Prop :=
  ∃ o, (economy B hB).Markov cost (shockLaw B) id (repayValue B high) vd
      (decision B high) (gbond (decision B high)) (fun _ _ => book high) o ∧
    (∀ s i, Support B (o s i)) ∧ (∀ s, decision B high s 0 = true) ∧
    ∀ t : ℝ, 0 < t → t ≤ 10 → (book high).bid.IsPriceAt t (price high) ∧
      ∀ s, (shockLaw B).real {ε | t ≤ B (o s 0 () ε).debt} = 1/2

include h0 hT in
theorem verified : Verified B hB high := by
  obtain ⟨o, he, hs⟩ := markov hB h0 hT high
  refine ⟨o, he, hs, ?_, fun t ht ht' => ⟨quote high ht ht', fun s =>
    sold_half h0 hT (hs s 0) ht ht'⟩⟩
  intro s
  simp only [decision, h0]
  cases high <;> fin_cases s <;> norm_num [repays, vr, vd, k]

include h0 hT in
/-- On *every* finite grid, each unit trades with probability 1/2 from zero debt,
at prices separated by 2/5. The bad state defaults on a nonvanishing interval. -/
theorem two_markov :
    Verified B hB true ∧ Verified B hB false ∧
    price true - price false = 2/5 ∧
    (∀ s j, decision B true s j = true) ∧
    (∀ j, decision B false 0 j = true) ∧
    (∀ j, decision B false 1 j = false ↔ 38/5 < B j) ∧
    decision B false 1 (Fin.last (n+1)) = false := by
  refine ⟨verified hB h0 hT _, verified hB h0 hT _, by norm_num [price], ?_, ?_, ?_, ?_⟩
  · intro s j
    have := bounds_ten hB hT j
    fin_cases s <;> norm_num [decision, repays, vr, vd, k] <;> linarith
  · intro j
    have := bounds_ten hB hT j
    norm_num [decision, repays, vr, vd, k]
    linarith
  · intro j
    norm_num [decision, repays, vr, vd, k]
    constructor <;> intro h <;> linarith
  · simp only [decision, hT]
    norm_num [repays, vr, vd, k]

end
end OR03.FiniteDebt
