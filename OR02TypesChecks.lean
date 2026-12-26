import OR02Types

/-!
# O-R02, finitely many private types and a numerical example
-/

open MeasureTheory Set Finset

namespace OR02

open OR01 OR01.Auction

namespace TypedAuction

/-- **Finitely many types.** The equilibrium condition is a finite average with the prior
probabilities of the types. -/
theorem isEq_finite {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (E : TypedAuction Θ) (κ : ℝ) (u p : ℝ → ℝ) :
    E.IsEq κ u p ↔ E.base.Admissible p ∧ ∀ z ∈ Set.Icc E.base.lo E.base.hi,
      p z * ∑ t, E.law.real {t} * ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ
        = ∑ t, E.law.real {t} * ∫ b in E.base.exec z, E.q t b * E.dens κ u p t b ∂E.base.μ := by
  have := E.prob
  unfold IsEq
  rw [and_congr_right_iff]
  intro _
  refine forall₂_congr fun z _ => ?_
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- Two equally likely types on the debt interval `[0, 1]`: the second type has more income, dislikes
debt more and repays more. Investors therefore face adverse selection. -/
noncomputable def twoTypes : TypedAuction Bool where
  base := sample
  mass := by
    change 0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1)
    simp
  law := (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false
  prob := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  y := fun t => if t then 1 else 3 / 2
  y_meas := measurable_of_finite _
  yl := 1
  Γ := 1 / 2
  y_mem := fun t => by cases t <;> norm_num
  W := fun t b => if t then -b else -(2 * b)
  W_meas := measurable_from_prod_countable_right fun t => by
    cases t
    · exact (measurable_const.mul measurable_id).neg
    · exact measurable_id.neg
  M := 2
  W_bdd := fun t b hb => by
    have h0 : (0 : ℝ) ≤ b := hb.1
    have h1 : b ≤ (1 : ℝ) := hb.2
    cases t <;> simp only [abs_neg, Bool.false_eq_true, ite_true, ite_false] <;>
      rw [abs_of_nonneg (by linarith)] <;> linarith
  Λ := 1
  W_osc := fun t t' b hb b' hb' => by
    have h0 : (0 : ℝ) ≤ b := hb.1
    have h1 : b ≤ (1 : ℝ) := hb.2
    have h2 : (0 : ℝ) ≤ b' := hb'.1
    have h3 : b' ≤ (1 : ℝ) := hb'.2
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith
  q := fun t b => if t then 1 - b / 2 else 1 - b / 4
  q_meas := measurable_from_prod_countable_right fun t => by
    cases t
    · exact measurable_const.sub (measurable_id.div_const _)
    · exact measurable_const.sub (measurable_id.div_const _)
  q_mem := fun t b hb => by
    have h0 : (0 : ℝ) ≤ b := hb.1
    have h1 : b ≤ (1 : ℝ) := hb.2
    change (1 / 2 : ℝ) ≤ _ ∧ _ ≤ (1 / 2 + 1 / 2 : ℝ)
    cases t <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith

/-- The theorem applies to the example. -/
theorem twoTypes_applies : ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃ p, twoTypes.IsEq 1 (crra γ) p ∧
    ∀ p', twoTypes.IsEq 1 (crra γ) p' →
      (∀ b ∈ Set.Icc (0 : ℝ) 1, sample.rev p' b = sample.rev p b) ∧
      ∀ z A, twoTypes.posterior 1 (crra γ) p' z A = twoTypes.posterior 1 (crra γ) p z A := by
  have hC : twoTypes.Consumes (Set.Icc (3 / 4) (9 / 4)) := by
    intro p hp t b hb
    have h := sample_cons p hp b hb
    have h1 : (3 / 4 : ℝ) ≤ 1 + sample.rev p b := h.1
    have h2 : 1 + sample.rev p b ≤ (7 / 4 : ℝ) := h.2
    change (if t then (1 : ℝ) else 3 / 2) + sample.rev p b ∈ _
    cases t <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith
  have hsmall : 1 * twoTypes.Λ * (Real.exp (1 * twoTypes.base.D
      * (twoTypes.base.hi - twoTypes.base.lo) / 4) - 1) < 4 := by
    change 1 * (1 : ℝ) * (Real.exp (1 * (1 / 2) * (1 - 0) / 4) - 1) < 4
    have h1 : (1 : ℝ) * (1 / 2) * (1 - 0) / 4 = 1 / 8 := by norm_num
    have h2 := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have h3 : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (1 / 8 : ℝ)
    rw [h1]
    nlinarith
  obtain ⟨ε, hε, h⟩ := twoTypes.crra_exists_unique (κ := 1) zero_le_one (by norm_num) (by norm_num)
    hC hsmall
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  obtain ⟨p, hp, hu⟩ := h γ h0 h1
  exact ⟨p, hp, fun p' hp' => ⟨(hu p' hp').1, fun z A => posterior_congr (hu p' hp').1 z A⟩⟩

end TypedAuction

end OR02
