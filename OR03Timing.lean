import OR03TimingBefore
import OR03TimingAfter

/-!
# Timing comparison for a single primitive economy

For each Gumbel scale and every sufficiently high debt ceiling b the economy supports
at least two pre-observation equilibria and at least three post-observation equilibria.
The same b and costs work on an interval of strictly positive CRRA coefficients and at zero.
-/

open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

lemma gumbel_mom (κ : ℝ) : FiniteMom (law κ) :=
  fun j => integrable_coordinate (integrable_gumbel κ) j

theorem timing_for_debt {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b)
    (hk : K (law κ) ≤ b / 1000) :
    ∃ η > 0, ∀ γ, 0 ≤ γ → γ < η → Result (law κ) b hb (crra γ) := by
  have hm := gumbel_mom κ
  have hp : ∀ v j, 0 < choiceLaw (law κ) v j := fun v j => by
    unfold law I
    rw [choiceLaw_gumbel hκ 1]
    exact logit_pos _ _ _
  obtain ⟨η,hη,H⟩ := crra_close (A := 1 + 2*b) (by linarith)
    (η := b / 1000) (by positivity)
  refine ⟨η,hη,fun γ hg hg' => ?_⟩
  have hu : LinearBand b (crra γ) := H γ hg hg'
  exact ⟨pre_equilibrium hm (gumbel_noTies hκ) hp hb hk hu true,
    pre_equilibrium hm (gumbel_noTies hκ) hp hb hk hu false,
    three_bands hκ hm hb hk hg hu⟩

theorem timing_triple {κ : ℝ} (hκ : 0 < κ) :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ η > 0, ∀ γ, 0 ≤ γ → γ < η → Result (law κ) b hb (crra γ) := by
  have hk : 0 ≤ K (law κ) := K_nn
  have hb : 0 < 1000 * K (law κ) + 1 := by positivity
  exact ⟨_,hb,timing_for_debt hκ hb (by linarith)⟩

end OR03.Timing
