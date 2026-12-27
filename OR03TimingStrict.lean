import OR03TimingProb

/-! Null ties for both margins when the government observes the issue shocks. -/
open MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

lemma coordinate_null {κ : ℝ} (hκ : 0 < κ) (i : I) (x : ℝ) :
    law κ {ε | ε i = x} = 0 := by
  have mp := measurePreserving_eval (fun _ : I => gumbel κ) i
  exact (mp.measure_preimage (measurableSet_singleton x).nullMeasurableSet).trans
    (gumbel_noAtoms hκ.ne' x)

lemma strict_ae {κ : ℝ} (hκ : 0 < κ) (d a c : ℝ) :
    ∀ᵐ ε ∂law κ, a + ε 0 ≠ c + ε 1 ∧ rep a c ε ≠ d := by
  have ht : NoTies (law κ) := gumbel_noTies hκ
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (ht 0 1 (by decide) (c-a)),
    measure_eq_zero_iff_ae_notMem.mp (coordinate_null hκ 0 (d-a)),
    measure_eq_zero_iff_ae_notMem.mp (coordinate_null hκ 1 (d-c))] with ε h h0 h1
  refine ⟨fun he => h (show ε 0 - ε 1 = c - a by linarith), fun he => ?_⟩
  unfold rep at he
  rcases le_total (a + ε 0) (c + ε 1) with ha | hc
  · rw [max_eq_right ha] at he
    exact h1 (show ε 1 = d - c by linarith)
  · rw [max_eq_left hc] at he
    exact h0 (show ε 0 = d - a by linarith)

end OR03.Timing
