import OR01Threshold
import OR01Four
import OR01Feasible
import OR01Gauss
import OR01Continuum

/-!
# O-R01, consequences for weak risk aversion with continuous debt, and non-vacuity checks
-/

open Finset

namespace OR01

/-- **Theorem A with continuous debt, CRRA.** If consumption stays in `[c0, c1]`, `c0 > 0`, at all
admissible bids, then for all small `γ ≥ 0` an equilibrium exists and is unique (in revenue at every
debt level and in the bid of every unit traded with positive probability). -/
theorem Auction.crra_exists_unique (E : Auction) {κ c0 c1 : ℝ} (hκ : 0 ≤ κ) (hc0 : 0 < c0)
    (hc : c0 ≤ c1)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Set.Icc E.lo E.hi, E.Y + E.rev p b ∈ Set.Icc c0 c1) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃ p, E.IsEq κ (crra γ) p ∧ ∀ p', E.IsEq κ (crra γ) p' →
      (∀ b ∈ Set.Icc E.lo E.hi, E.rev p' b = E.rev p b) ∧
        ∀ z ∈ Set.Icc E.lo E.hi, 0 < E.μ (E.exec z) → p' z = p z := by
  have hc1 : 0 < c1 := hc0.trans_le hc
  have cont : ∀ c : ℝ, 0 < c → ContinuousAt (fun γ : ℝ => c ^ (-γ)) 0 := fun c h =>
    (Real.continuousAt_const_rpow h.ne').comp continuous_neg.continuousAt
  have hF : ContinuousAt (fun γ : ℝ => (c0 ^ (-γ) - c1 ^ (-γ))
      * (Real.exp (κ * c1 ^ (-γ) * E.D * (E.hi - E.lo) / 4) - 1) - c1 ^ (-γ)) 0 := by
    have h0 := cont c0 hc0
    have h1 := cont c1 hc1
    exact ((h0.sub h1).mul ((Real.continuous_exp.continuousAt.comp
      ((((continuousAt_const.mul h1).mul continuousAt_const).mul continuousAt_const).div_const
        4)).sub continuousAt_const)).sub h1
  have hneg : (fun γ : ℝ => (c0 ^ (-γ) - c1 ^ (-γ))
      * (Real.exp (κ * c1 ^ (-γ) * E.D * (E.hi - E.lo) / 4) - 1) - c1 ^ (-γ)) 0 < 0 := by simp
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (gt_mem_nhds hneg))
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  have := h (y := γ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h1)
  refine E.exists_unique hκ (Real.rpow_pos_of_pos hc1 _) ?_ (crra_slopeRange h0 hc0) hC
    (by linarith)
  rw [sub_nonneg]
  exact Real.rpow_le_rpow_of_nonpos hc0 hc (by linarith)

/-! ### The hypotheses can be met -/

/-- Debt uniform on `[0, 1]`, value of debt falling from 1 to 1/2, income 1. -/
noncomputable def sample : Auction where
  lo := 0
  a := 1 / 4
  hi := 1
  hlo := by norm_num
  hhi := by norm_num
  μ := MeasureTheory.volume.restrict (Set.Icc 0 1)
  fin := by constructor; simp
  up_pos := fun z hz => by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc (by linarith [hz.1]) le_rfl), Real.volume_Icc]
    exact ENNReal.ofReal_pos.2 (by linarith [hz.2])
  dn_pos := fun z hz => by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc le_rfl (by linarith [hz.2])), Real.volume_Icc]
    exact ENNReal.ofReal_pos.2 (by linarith [hz.1])
  Y := 1
  q := fun b => 1 - b / 2
  q_meas := by fun_prop
  l := 1 / 2
  D := 1 / 2
  q_mem := fun b hb => ⟨by linarith [hb.2], by linarith [hb.1]⟩
  W := fun b => -b
  W_meas := by fun_prop
  M := 1
  W_bdd := fun b hb => by rw [abs_neg, abs_of_nonneg hb.1]; exact hb.2

lemma sample_cons (p : ℝ → ℝ) (hp : sample.Admissible p) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    sample.Y + sample.rev p b ∈ Set.Icc (3 / 4 : ℝ) (7 / 4) := by
  have hI : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable p MeasureTheory.volume x y := fun x hx y hy =>
    Auction.ii (E := sample) hp.integrable hx hy
  have h2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ p z ∧ p z ≤ 1 := fun z hz => by
    have := hp.2 z hz
    exact ⟨this.1, this.2.trans (by simp [sample]; norm_num)⟩
  have ha : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  change 1 + ∫ z in (1 / 4 : ℝ)..b, p z ∈ _
  rcases le_total (1 / 4) b with h | h
  · have u := intervalIntegral.integral_mono_on h (hI _ ha _ hb) (intervalIntegrable_const (c := 1))
      fun z hz => (h2 z ⟨by linarith [hz.1], hz.2.trans hb.2⟩).2
    have l := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := 0)) (hI _ ha _ hb)
      fun z hz => by linarith [(h2 z ⟨by linarith [hz.1], hz.2.trans hb.2⟩).1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_zero] at u l
    constructor <;> linarith [hb.2]
  · rw [intervalIntegral.integral_symm]
    have u := intervalIntegral.integral_mono_on h (hI _ hb _ ha) (intervalIntegrable_const (c := 1))
      fun z hz => (h2 z ⟨hb.1.trans hz.1, by linarith [hz.2]⟩).2
    have l := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := 0)) (hI _ hb _ ha)
      fun z hz => by linarith [(h2 z ⟨hb.1.trans hz.1, by linarith [hz.2]⟩).1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_zero] at u l
    constructor <;> linarith [hb.1]

/-- Theorem A with continuous debt applies to the sample, for every noise scale. -/
theorem sample_applies {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃ p, sample.IsEq κ (crra γ) p := by
  obtain ⟨ε, hε, h⟩ := sample.crra_exists_unique hκ (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 7 / 4) fun p hp b hb => sample_cons p hp b hb
  exact ⟨ε, hε, fun γ h0 h1 => let ⟨p, hp, _⟩ := h γ h0 h1; ⟨p, hp⟩⟩

end OR01
