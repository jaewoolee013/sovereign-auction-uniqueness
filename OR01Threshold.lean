import OR01Sharp
import OR01Family

/-!
# O-R01, closed-form thresholds and a common threshold for an explicit class
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

open Economy

lemma crra_slopeRange {γ lo hi : ℝ} (hγ : 0 ≤ γ) (hlo : 0 < lo) :
    SlopeRange (crra γ) (hi ^ (-γ)) (lo ^ (-γ) - hi ^ (-γ)) (Set.Icc lo hi) := by
  refine slopeRange_of_deriv (fun c hc => hasDerivAt_crra (hlo.trans_le hc.1)) fun c hc => ?_
  have hc0 := hlo.trans_le hc.1
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hc0 hc.2 (by linarith)
  · rw [add_sub_cancel]
    exact Real.rpow_le_rpow_of_nonpos hlo hc.1 (by linarith)

lemma cara_slopeRange {γ lo hi : ℝ} (hγ : 0 ≤ γ) :
    SlopeRange (cara γ) (Real.exp (-(γ * hi))) (Real.exp (-(γ * lo)) - Real.exp (-(γ * hi)))
      (Set.Icc lo hi) := by
  refine slopeRange_of_deriv (fun c _ => hasDerivAt_cara γ c) fun c hc => ?_
  constructor
  · exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hc.2 hγ])
  · rw [add_sub_cancel]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hc.1 hγ])

/-- the arithmetic behind the closed form -/
lemma closed_form {m r x : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hx : 0 < x) (hr0 : 0 ≤ r)
    (hr : r < -Real.log (1 - Real.exp (-x))) :
    (Real.exp r * m - m) * (Real.exp (m * x) - 1) < m := by
  have h1 : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h2 : Real.exp r * (1 - Real.exp (-x)) < 1 := by
    have := Real.exp_lt_exp.2 hr
    rw [Real.exp_neg, Real.exp_log h1] at this
    calc Real.exp r * (1 - Real.exp (-x)) < (1 - Real.exp (-x))⁻¹ * (1 - Real.exp (-x)) :=
          mul_lt_mul_of_pos_right this h1
      _ = 1 := inv_mul_cancel₀ h1.ne'
  have h3 : Real.exp (m * x) ≤ Real.exp x :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : 1 ≤ Real.exp r := Real.one_le_exp hr0
  have h5 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h6 : (Real.exp r - 1) * (Real.exp x - 1) < 1 := by
    have h7 : 0 < Real.exp x := Real.exp_pos x
    have h8 := mul_lt_mul_of_pos_right h2 h7
    have h9 : Real.exp r * (1 - Real.exp (-x)) * Real.exp x = Real.exp r * (Real.exp x - 1) := by
      rw [mul_assoc, sub_mul, one_mul, mul_comm (Real.exp (-x)), h5]
    rw [h9] at h8
    nlinarith
  have h10 : (Real.exp r - 1) * (Real.exp (m * x) - 1) ≤ (Real.exp r - 1) * (Real.exp x - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h11 := mul_lt_mul_of_pos_right (h10.trans_lt h6) hm
  linarith

/-- **CRRA threshold in closed form.** Known spending; consumption between `lo` and `hi ≥ 1` at all
bids that can break even; lenders' values of a unit of debt differ by at most `D`. Then
`γ log (hi / lo) < - log (1 - exp (- κ D size / 4))` implies exactly one equilibrium. -/
theorem crra_threshold [Nonempty ι] (E : Economy ι X S) {κ γ l D lo hi : ℝ} (hκ : 0 ≤ κ)
    (hγ : 0 ≤ γ) (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hlo : 0 < lo) (hhi : 1 ≤ hi) (hle : lo ≤ hi)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ Set.Icc lo hi)
    (hx : 0 < κ * D * E.size)
    (hsmall : γ * Real.log (hi / lo) < -Real.log (1 - Real.exp (-(κ * D * E.size / 4)))) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) (crra γ) e.1 e.2 := by
  have hh0 : 0 < hi := by linarith
  have hm : 0 < hi ^ (-γ) := Real.rpow_pos_of_pos hh0 _
  have hm1 : hi ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hhi (by linarith)
  have hr : lo ^ (-γ) = Real.exp (γ * Real.log (hi / lo)) * hi ^ (-γ) := by
    rw [Real.rpow_def_of_pos hlo, Real.rpow_def_of_pos hh0, ← Real.exp_add,
      Real.log_div hh0.ne' hlo.ne']
    congr 1; ring
  have hr0 : 0 ≤ γ * Real.log (hi / lo) :=
    mul_nonneg hγ (Real.log_nonneg ((one_le_div hlo).2 hle))
  have key := closed_form hm hm1 (by positivity : 0 < κ * D * E.size / 4) hr0 hsmall
  refine existsUnique_slope_exp hκ hm ?_ (crra_slopeRange hγ hlo) hg hQ hC ?_
  · rw [sub_nonneg]
    exact Real.rpow_le_rpow_of_nonpos hlo hle (by linarith)
  · rw [hr, show κ * hi ^ (-γ) * D * E.size / 4 = hi ^ (-γ) * (κ * D * E.size / 4) by ring]
    exact key

/-- **CARA threshold in closed form**, same setting with `hi ≥ 0`. -/
theorem cara_threshold [Nonempty ι] (E : Economy ι X S) {κ γ l D lo hi : ℝ} (hκ : 0 ≤ κ)
    (hγ : 0 ≤ γ) (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) (hhi : 0 ≤ hi) (hle : lo ≤ hi)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ Set.Icc lo hi)
    (hx : 0 < κ * D * E.size)
    (hsmall : γ * (hi - lo) < -Real.log (1 - Real.exp (-(κ * D * E.size / 4)))) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) (cara γ) e.1 e.2 := by
  have hm : 0 < Real.exp (-(γ * hi)) := Real.exp_pos _
  have hm1 : Real.exp (-(γ * hi)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hr : Real.exp (-(γ * lo)) = Real.exp (γ * (hi - lo)) * Real.exp (-(γ * hi)) := by
    rw [← Real.exp_add]; congr 1; ring
  have key := closed_form hm hm1 (by positivity : 0 < κ * D * E.size / 4)
    (mul_nonneg hγ (sub_nonneg.2 hle)) hsmall
  refine existsUnique_slope_exp hκ hm ?_ (cara_slopeRange hγ) hg hQ hC ?_
  · rw [sub_nonneg]; exact Real.exp_le_exp.2 (by nlinarith)
  · rw [hr, show κ * Real.exp (-(γ * hi)) * D * E.size / 4
      = Real.exp (-(γ * hi)) * (κ * D * E.size / 4) by ring]
    exact key

/-- **Question B, positive part.** One threshold `ε` works for every economy (any debt grid, any
continuation values, any income) whose stakes-to-noise ratio `κ D size` is at most `G` and whose
consumption stays within a factor `R` below some level `hi ≥ 1`. -/
theorem common_threshold_crra {G R : ℝ} (hG : 0 < G) (hR : 1 < R) :
    ∃ ε > 0, ∀ (n : ℕ) (E : Economy (Fin (n + 1)) X S) (κ γ l D lo hi : ℝ), 0 ≤ κ → 0 ≤ γ → γ < ε →
      (∀ x x', E.g x = E.g x') → (∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) →
      0 < lo → 1 ≤ hi → lo ≤ hi → hi ≤ R * lo →
      (∀ p ∈ (box l D : Set (Fin (n + 1) → ℝ)), ∀ x j, E.cons p x j ∈ Set.Icc lo hi) →
      0 < κ * D * E.size → κ * D * E.size ≤ G →
      ∃! e : (Fin (n + 1) → ℝ) × (X → Fin (n + 1) → ℝ),
        IsEquilibrium E (logit κ) (crra γ) e.1 e.2 := by
  have h1 : Real.exp (-(G / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : 0 < Real.exp (-(G / 4)) := Real.exp_pos _
  have h3 : 0 < -Real.log (1 - Real.exp (-(G / 4))) := by
    rw [neg_pos]; exact Real.log_neg (by linarith) (by linarith)
  have hlR : 0 < Real.log R := Real.log_pos hR
  refine ⟨-Real.log (1 - Real.exp (-(G / 4))) / Real.log R, div_pos h3 hlR, ?_⟩
  intro n E κ γ l D lo hi hκ hγ hγε hg hQ hlo hhi hle hR' hC hx hxG
  refine crra_threshold E hκ hγ hg hQ hlo hhi hle hC hx ?_
  rw [lt_div_iff₀ hlR] at hγε
  have h4 : Real.log (hi / lo) ≤ Real.log R :=
    Real.log_le_log (div_pos (by linarith) hlo) ((div_le_iff₀ hlo).2 hR')
  have h5 : -Real.log (1 - Real.exp (-(G / 4))) ≤ -Real.log (1 - Real.exp (-(κ * D * E.size / 4))) := by
    refine neg_le_neg (Real.log_le_log ?_ ?_)
    · have : Real.exp (-(κ * D * E.size / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    · have := Real.exp_le_exp.2 (show -(G / 4) ≤ -(κ * D * E.size / 4) by linarith)
      linarith
  calc γ * Real.log (hi / lo) ≤ γ * Real.log R := mul_le_mul_of_nonneg_left h4 hγ
    _ < _ := hγε.trans_le h5

end OR01
