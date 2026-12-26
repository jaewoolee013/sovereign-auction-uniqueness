import OR01Arum
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# O-R01, shocks with light tails, in particular normal shocks

Logit probabilities decay exponentially in the value gap. Shocks with finite exponential moments of
every order produce faster decay, so they are not logit.
-/

open Finset MeasureTheory Filter Topology ProbabilityTheory

namespace OR01

theorem lightTail_not_logit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmom : ∀ a : ℝ, Integrable (fun x => Real.exp (a * x)) ν) :
    ¬ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ := by
  rintro ⟨κ, hκ, h⟩
  set a := 2 * (κ + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  set M₁ := mgf (fun x : ℝ => x) ν a with hM₁
  set M₂ := mgf (fun x : ℝ => x) ν (-a) with hM₂
  have hM₁0 : 0 ≤ M₁ := mgf_nonneg
  have hM₂0 : 0 ≤ M₂ := mgf_nonneg
  have : IsProbabilityMeasure (iid ν) := by unfold iid; infer_instance
  -- upper bound for the probability of an alternative that is worse by `s`
  have hup : ∀ s : ℝ, 0 ≤ s →
      arum (iid ν) ![0, 0, -s] 2 ≤ Real.exp (-(κ + 1) * s) * (M₁ + M₂) := by
    intro s hs
    have e1 : (iid ν).real {ε | s / 2 ≤ ε 2} = ν.real {x | s / 2 ≤ x} := by
      have := (measurePreserving_eval (fun _ : Fin 3 => ν) 2).measureReal_preimage
        (measurableSet_le measurable_const measurable_id : MeasurableSet {x : ℝ | s / 2 ≤ x}).nullMeasurableSet
      exact this
    have e2 : (iid ν).real {ε | ε 0 ≤ -(s / 2)} = ν.real {x | x ≤ -(s / 2)} := by
      have := (measurePreserving_eval (fun _ : Fin 3 => ν) 0).measureReal_preimage
        (measurableSet_le measurable_id measurable_const : MeasurableSet {x : ℝ | x ≤ -(s / 2)}).nullMeasurableSet
      exact this
    have b1 := measure_ge_le_exp_mul_mgf (μ := ν) (X := fun x => x) (s / 2) ha0 (hmom a)
    have b2 := measure_le_le_exp_mul_mgf (μ := ν) (X := fun x => x) (-(s / 2))
      (neg_nonpos.2 ha0) (hmom (-a))
    have hsub : {ε : Fin 3 → ℝ | ∀ i, (![0, 0, -s] : Fin 3 → ℝ) i + ε i
        ≤ (![0, 0, -s] : Fin 3 → ℝ) 2 + ε 2} ⊆ {ε | s / 2 ≤ ε 2} ∪ {ε | ε 0 ≤ -(s / 2)} := by
      intro ε hε
      have h0 := hε 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val, zero_add] at h0
      by_cases hc : s / 2 ≤ ε 2
      · exact Or.inl hc
      · exact Or.inr (show ε 0 ≤ -(s / 2) by linarith [not_le.1 hc])
    have h1 : arum (iid ν) ![0, 0, -s] 2
        ≤ (iid ν).real {ε | s / 2 ≤ ε 2} + (iid ν).real {ε | ε 0 ≤ -(s / 2)} := by
      unfold arum
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [e1, e2] at h1
    have x1 : -a * (s / 2) = -(κ + 1) * s := by rw [ha]; ring
    have x2 : - -a * (-(s / 2)) = -(κ + 1) * s := by rw [ha]; ring
    rw [x1] at b1; rw [x2] at b2
    rw [mul_add]
    exact h1.trans (add_le_add b1 b2)
  -- lower bound from logit
  have hlow : ∀ s : ℝ, 0 ≤ s → Real.exp (-κ * s) / 3 ≤ arum (iid ν) ![0, 0, -s] 2 := by
    intro s hs
    rw [h]
    unfold logit
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, Real.exp_zero]
    rw [show κ * -s = -κ * s by ring]
    have : Real.exp (-κ * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
  set s := Real.log (3 * (M₁ + M₂) + 1) with hs
  have hs0 : 0 ≤ s := Real.log_nonneg (by linarith)
  have h1 := (hlow s hs0).trans (hup s hs0)
  have h2 : Real.exp (-(κ + 1) * s) = Real.exp (-κ * s) * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-s) = (3 * (M₁ + M₂) + 1)⁻¹ := by
    rw [Real.exp_neg, hs, Real.exp_log (by linarith)]
  rw [h2, h3, div_eq_mul_inv, mul_assoc] at h1
  have h4 := le_of_mul_le_mul_left h1 (Real.exp_pos _)
  have h5 : 0 < 3 * (M₁ + M₂) + 1 := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ h5] at h4
  linarith

/-- **Normal shocks refute the conjecture.** With i.i.d. normal preference shocks of any mean and
any positive variance there is one fixed economy (decreasing continuation values, positive value
of debt, positive consumption) with at least three equilibria at risk neutrality and for every
CRRA and every CARA coefficient below some `ε > 0`. -/
theorem normal_multiplicity (m : ℝ) {σ2 : NNReal} (hσ : σ2 ≠ 0) {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) :
    ∃ E : Economy (Fin 3) Unit Unit, E.β = β ∧ E.δ = δ ∧ StrictAnti E.EV ∧ StrictAnti E.EQ ∧
      (∀ j, 0 < E.EQ j) ∧ (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ThreeEquilibria E (arum (iid (gaussianReal m σ2))) (crra γ) ∧
        ThreeEquilibria E (arum (iid (gaussianReal m σ2))) (cara γ) := by
  have : NullSingletonClass (gaussianReal m σ2) := nullSingletonClass_gaussianReal hσ
  have : (gaussianReal m σ2).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' m hσ).isOpenPosMeasure
  exact (iid_dichotomy (gaussianReal m σ2) hβ hδ).resolve_left
    (lightTail_not_logit _ fun a => integrable_exp_mul_gaussianReal a)

end OR01
