import OR02Dynamic
import OR02Perpetual
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# O-R02, Gumbel shocks have a finite mean; statements for logit shocks in the infinite horizon
-/

open Finset MeasureTheory

namespace OR02

open OR01

lemma abs_log_le {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ 2 * x ^ (1 / 2 - 1 : ℝ) + x := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have hp : 0 < x ^ (1 / 2 - 1 : ℝ) := Real.rpow_pos_of_pos hx _
  have h2 := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hx] at h2
  rw [abs_le]; constructor <;> linarith

lemma integrable_log_clock : Integrable Real.log clock := by
  unfold clock
  rw [integrable_withDensity_iff (by fun_prop) (Filter.Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  have g1 := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul 2
  have g2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine (g1.add g2).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 < x := hx
  have he := Real.exp_pos (-x)
  rw [ENNReal.toReal_ofReal he.le, Real.norm_eq_abs, abs_mul, abs_of_pos he]
  have h1 := mul_le_mul_of_nonneg_right (abs_log_le hx0) he.le
  have h2 : x ^ (2 - 1 : ℝ) = x := by norm_num
  simp only [Pi.add_apply]
  rw [h2]
  linarith

/-- Gumbel shocks have a finite mean. -/
theorem integrable_gumbel (κ : ℝ) : Integrable (fun x : ℝ => x) (gumbel κ) := by
  unfold gumbel
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (integrable_log_clock.neg.div_const κ)

lemma integrable_coordinate {ι : Type*} [Fintype ι] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => x) ν) (j : ι) :
    Integrable (fun ε : ι → ℝ => ε j) (Measure.pi fun _ => ν) :=
  (measurePreserving_eval (fun _ : ι => ν) j).integrable_comp_of_integrable hν

/-- **Uniqueness for given continuation values, multiplicity in the infinite horizon.** Logit shocks
(independent Gumbel shocks of any scale), `0 < β ≤ δ ≤ 1`, `β < 1`. There are one economy with
borrowing at every date and one `ε > 0` such that for every CRRA coefficient `γ ∈ [0, ε)`:
* for all continuation values `V` and all `Q` with values in `[0, 1]` the auction has exactly one
  equilibrium, in every state and at every inherited debt level;
* there are nevertheless two Markov equilibria of the infinite-horizon model, one without default
  and a price of `δ` for new debt, one with default and a price of `δ / 2`. -/
theorem static_not_dynamic {κ : ℝ} (hκ : 0 < κ) {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ)
    (hδ1 : δ ≤ 1) (hβ1 : β < 1) :
    ∃ (R : Repeated (Fin 2) Unit (Fin 2)) (h : Fin 2 → ℝ), R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      R.debt 0 = 0 ∧ 0 < R.debt 1 ∧ (∀ s, 0 < h s) ∧ ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        (∀ V Q : Fin 2 → Fin 2 → ℝ, (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ 1) → ∀ s b,
          ∃! e : (Fin 2 → ℝ) × (Unit → Fin 2 → ℝ),
            IsEquilibrium (R.stage V Q s b) (logit κ) (crra γ) e.1 e.2) ∧
        ∃ (VR VR' : Fin 2 → Fin 2 → ℝ) (VD VD' : Fin 2 → ℝ) (d d' : Fin 2 → Fin 2 → Bool)
          (Q Q' : Fin 2 → Fin 2 → ℝ) (q q' : Fin 2 → Fin 2 → Quotes (Fin 2))
          (o o' : Fin 2 → Fin 2 → Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
          R.Markov h (Measure.pi fun _ => gumbel κ) (crra γ) VR VD d Q q o ∧
          R.Markov h (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' d' Q' q' o' ∧
          (∀ s i, d s i = true) ∧ (∀ s i, d' s i = false ↔ s = 1 ∧ i = 1) ∧
          ∀ s i t c c', 0 < t → t ≤ R.debt 1 → (q s i).bid.IsPriceAt t c →
            (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ / 2 := by
  have hpos : ∀ v j, 0 < choiceLaw (Measure.pi fun _ : Fin 2 => gumbel κ) v j := fun v j => by
    rw [choiceLaw_gumbel hκ 1]; exact logit_pos _ _ _
  obtain ⟨R, h, h1, h2, h3, h4, h5, h6, h7, ε, hε, H⟩ := dynamic_multiplicity
    (fun j => integrable_coordinate (integrable_gumbel κ) j) (gumbel_noTies hκ) hpos hβ hβδ hδ1 hβ1
  obtain ⟨ε', hε', H'⟩ := R.stage_threshold (B := 1) hκ.le zero_le_one zero_le_one
    (crra_linearLimit (a := 1) (b := 1 + 2 * R.debt 1) one_pos) fun s b p hp x j =>
      h7 0 0 s b p x j fun k => by have := hp k; rwa [h2, mul_one] at this
  exact ⟨R, h, h1, h2, h3, h4, h5, h6, min ε ε', lt_min hε hε', fun γ g0 g1 =>
    ⟨H' γ g0 (g1.trans_le (min_le_right _ _)), H γ g0 (g1.trans_le (min_le_left _ _))⟩⟩

end OR02
