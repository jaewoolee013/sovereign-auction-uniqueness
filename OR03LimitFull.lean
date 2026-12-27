import OR03LimitBellman

/-!
# Continuous debt, full support, explicit Markov equilibria

A one-period bond, independent fair public states, and a fixed private target
distributed as ν, observed only on repayment. The set of unit positions is
(0,10]. Price priority accepts a prefix. A feasible allocation is any measurable
set of positions of the correct volume, including all equal-price rationings.
The equilibrium is checked against this larger deviation set.
-/
open MeasureTheory
namespace OR03.Full.ContinuousDebt
noncomputable section

structure Profile where
  repay : ℝ → ℝ
  excluded : Fin 2 → ℝ
  rule : Fin 2 → ℝ → Bool
  payout : Fin 2 → ℝ → ℝ
  rate : ℝ → ℝ
  issue : ℝ → ℝ

def Profile.V (P : Profile) (s : Fin 2) (z : ℝ) :=
  if P.rule s z then P.repay z else P.excluded s

def Profile.pay (P : Profile) (b x z : ℝ) (S : Set ℝ) :=
  20 - b + (∫ t in S, P.rate t) + 1/2 * ((P.V 0 z + P.V 1 z)/2) + eps x z

def Profile.chosen (P : Profile) (b x : ℝ) :=
  P.pay b x (P.issue x) (Set.Ioc 0 (P.issue x))

def Fill (S : Set ℝ) (z : ℝ) : Prop :=
  MeasurableSet S ∧ S ⊆ Set.Ioc (0:ℝ) 10 ∧ volume.real S = z

/-- Stationary, one-period, discriminating-price equilibrium. No outstanding
bond survives maturity. A prefix of length zero is empty. Values and rates
can be restricted to these functional forms because we prove existence only. -/
structure Equilibrium (P : Profile) : Prop where
  meas : Measurable P.issue
  ruleMeas : ∀ s, MeasurableSet {b | P.rule s b = true}
  quote : Continuous P.rate ∧ Antitone P.rate
  bidBounds : ∀ t ∈ Set.Ioc (0:ℝ) 10, 0 ≤ P.rate t ∧ P.rate t ≤ 4/5
  clears : ∀ x ∈ Set.Icc (0:ℝ) 10, P.issue x ∈ Set.Icc (0:ℝ) 10 ∧
    Fill (Set.Ioc 0 (P.issue x)) (P.issue x)
  priority : ∀ x ∈ Set.Icc (0:ℝ) 10, ∀ t ∈ Set.Ioc 0 (P.issue x), ∀ u ∈ Set.Ioc (P.issue x) 10,
    P.rate u ≤ P.rate t
  consumption : ∀ b ∈ Set.Icc (0:ℝ) 10, ∀ z ∈ Set.Icc (0:ℝ) 10, ∀ S, Fill S z →
    0 < 20 - b + ∫ t in S, P.rate t
  optimal : ∀ b ∈ Set.Icc (0:ℝ) 10, ∀ x ∈ Set.Icc (0:ℝ) 10, ∀ z ∈ Set.Icc (0:ℝ) 10,
    ∀ S, Fill S z → P.pay b x z S ≤ P.chosen b x
  zeroProfit : ∀ t ∈ Set.Ioc (0:ℝ) 10, P.rate t * ν.real {x | t ≤ P.issue x} =
    4/5 * ∫ x in {x | t ≤ P.issue x}, (P.payout 0 (P.issue x) + P.payout 1 (P.issue x))/2 ∂ν
  repay : ∀ b ∈ Set.Icc (0:ℝ) 10, Integrable (P.chosen b) ν ∧
    P.repay b = ∫ x, P.chosen b x ∂ν
  exclusion : ∀ s, P.excluded s = 20 - cost s + 1/2 * ((P.excluded 0 + P.excluded 1)/2)
  decision : ∀ s b, b ∈ Set.Icc (0:ℝ) 10 → (P.rule s b = true ↔ P.excluded s ≤ P.repay b)
  maturity : ∀ s b, b ∈ Set.Icc (0:ℝ) 10 → P.payout s b = if P.rule s b then 1 else 0

def solution (high : Bool) : Profile :=
  ⟨R high, vd, d high, Q high, q high, fun x => x⟩

lemma chosen_eq (high : Bool) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (solution high).chosen b x = chosenPay high b x := by
  change 20 - b + (∫ t in Set.Ioc 0 x, q high t) + 1/2 * future high x + eps x x = _
  rw [prefix_pays high hx]
  rfl

lemma bounded_deviation (high : Bool) (b x : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 10)
    {S : Set ℝ} (hf : Fill S z) : (solution high).pay b x z S ≤
      20 - b + rev high z + 1/2 * future high z + eps x z := by
  exact add_le_add_left (add_le_add_left (add_le_add_right
    (prefix_best high hz hf.1 hf.2.1 hf.2.2) _) _) _

theorem strictDeviation (high : Bool) (b : ℝ) {x z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10)
    (hz : z ∈ Set.Icc (0:ℝ) 10) {S : Set ℝ} (hf : Fill S z) (hne : z ≠ x) :
    (solution high).pay b x z S < (solution high).chosen b x := by
  rw [chosen_eq high b hx.1]
  exact (bounded_deviation high b x hz hf).trans_lt (target_opt high b hx hz hne)

theorem equilibrium (high : Bool) : Equilibrium (solution high) := by
  refine ⟨measurable_id, fun s => ?_, ⟨q_cont high, q_anti high⟩, fun t _ => ?_,
    fun x hx => ?_, fun x _ t ht u hu => ?_, fun b hb z _ S hf => ?_,
    fun b _ x hx z hz S hf => ?_, fun _ ht => zeroProfit_measure high ht, fun b _ => ?_,
    fun s => ?_, fun s b _ => ?_, fun _ _ _ => rfl⟩
  · have he : {b | (solution high).rule s b = true} = Set.Iic (K high - vd s) := by
      ext b
      simp [solution, d, R]
      constructor
      · intro h; have h' := of_decide_eq_true h; linarith
      · intro h; apply decide_eq_true; linarith
    rw [he]
    exact measurableSet_Iic
  · exact ⟨le_trans (by norm_num) (q_bounds high t).1, (q_bounds high t).2⟩
  · exact ⟨hx, measurableSet_Ioc, Set.Ioc_subset_Ioc le_rfl hx.2, prefix_size hx.1⟩
  · exact q_anti high (ht.2.trans hu.1.le)
  · have hp : 0 ≤ ∫ t in S, q high t :=
      integral_nonneg fun t => le_trans (by norm_num) (q_bounds high t).1
    exact add_pos_of_pos_of_nonneg (by linarith [hb.2]) hp
  · by_cases he : z = x
    · subst z
      rw [chosen_eq high b hx.1]
      exact bounded_deviation high b x hx hf
    · exact (strictDeviation high b hx hz hf he).le
  · have he : (solution high).chosen b =ᵐ[ν] chosenPay high b := by
      filter_upwards [supp] with x hx
      exact chosen_eq high b hx.1
    exact ⟨(chosen_int high b).congr he.symm, (bellman high b).trans (integral_congr_ae he.symm)⟩
  · fin_cases s <;> norm_num [solution, vd, cost]
  · simp [solution, d]

/-- All open quantity intervals are used in a reached auction. Every actual
unit trades with probability at least 1/2. The price wedge is at least 6/25. -/
theorem fullMultiplicity :
    Equilibrium (solution true) ∧ Equilibrium (solution false) ∧
    (∀ high s, (solution high).rule s 0 = true) ∧
    (∀ high a b, 0 ≤ a → a < b → b ≤ 10 →
      0 < ν.real {x | (solution high).issue x ∈ Set.Ioo a b}) ∧
    ∀ t ∈ Set.Ioc (0:ℝ) 10,
      (∀ high, 1/2 ≤ ν.real {x | t ≤ (solution high).issue x}) ∧
      6/25 ≤ (solution true).rate t - (solution false).rate t := by
  refine ⟨equilibrium true, equilibrium false, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · intro high s
    cases high <;> fin_cases s <;> norm_num [solution, d, vd, R, K]
  · intro high a b h0 hab h1
    change 0 < ν.real (Set.Ioo a b)
    rw [full_support h0 hab h1]
    exact div_pos (by linarith) (by norm_num)
  · intro high
    change 1/2 ≤ ν.real {x | t ≤ x}
    rw [sale_measure ht]
    linarith [ht.2]
  · change 6/25 ≤ q true t - q false t
    simp only [q, ite_true, Bool.false_eq_true, ite_false, sub_sub_cancel]
    rw [le_div_iff₀ (denom t)]
    linarith [le_min ht.1.le (show (0:ℝ) ≤ 8 by norm_num)]

/-- Given a repayment auction, the unconditional one-step default probability,
averaged over the next public state, differs by 3/10. -/
def nextDefault (P : Profile) : ℝ :=
  (ν.real {x | P.rule 0 (P.issue x) = false} + ν.real {x | P.rule 1 (P.issue x) = false})/2

theorem defaultGap :
    nextDefault (solution true) = 0 ∧ nextDefault (solution false) = 3/10 := by
  have hz : ∀ high s, (high = true ∨ s = 0) →
      ν.real {x | (solution high).rule s ((solution high).issue x) = false} = 0 := by
    intro high s hs
    have he : ν.real {x | (solution high).rule s ((solution high).issue x) = false} =
        ν.real ∅ := by
      apply measureReal_congr
      apply Filter.eventuallyEqSet_iff.mpr
      filter_upwards [supp] with x hx
      have h := hx.2
      cases high <;> fin_cases s <;> simp at hs <;> norm_num [solution, d, vd, R, K] <;> linarith
    simpa using he
  have hl : {x | (solution false).rule 1 ((solution false).issue x) = false} =
      Set.Ioi (8:ℝ) := by
    ext x
    norm_num [solution, d, vd, R, K]
    constructor <;> intro h <;> linarith
  have hp : ν.real (Set.Ioi (8:ℝ)) = 3/5 := by
    have h := int_expect ((integrable_const (μ:=ν) (1:ℝ)).indicator
      (measurableSet_Ioi (a:=(8:ℝ))))
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      show (Set.Ioi (8:ℝ)).indicator (fun _ => (1:ℝ)) = (fun x => if 8 < x then 1 else 0) by
        funext x; simp [Set.indicator], expect_tail (by norm_num) (by norm_num)] at h
    linarith
  unfold nextDefault
  rw [hz true 0 (.inl rfl), hz true 1 (.inl rfl), hz false 0 (.inr rfl), hl, hp]
  norm_num

end
end OR03.Full.ContinuousDebt
