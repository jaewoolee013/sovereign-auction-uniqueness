import OR01Continuum
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# O-R02, the interaction bound for integrals

If two weight functions have a ratio between `exp α` and `exp (α + R)`, then the logarithm of the
mean of `exp θ` under the two weights differs by at most `W R / 4`, where `W` is the range of `θ`.
-/

open MeasureTheory Set Filter Topology

namespace OR02

open OR01

variable {ν : Measure ℝ} {w w' θ : ℝ → ℝ} {B : ℝ}

lemma integrable_tilt (hw : Integrable w ν) (hθm : AEStronglyMeasurable θ ν)
    (hθ : ∀ᵐ b ∂ν, |θ b| ≤ B) (t : ℝ) : Integrable (fun b => w b * Real.exp (t * θ b)) ν := by
  refine hw.mul_bdd (c := Real.exp (|t| * B)) ?_ ?_
  · exact (Real.continuous_exp.measurable.comp_aemeasurable
      (hθm.aemeasurable.const_mul t)).aestronglyMeasurable
  · filter_upwards [hθ] with b hb
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

lemma integral_tilt_pos (hw : Integrable w ν) (hw0 : ∀ᵐ b ∂ν, 0 ≤ w b) (hpos : 0 < ∫ b, w b ∂ν)
    (hθm : AEStronglyMeasurable θ ν) (hθ : ∀ᵐ b ∂ν, |θ b| ≤ B) (t : ℝ) :
    0 < ∫ b, w b * Real.exp (t * θ b) ∂ν := by
  have h1 : 0 < Real.exp (-(|t| * B)) * ∫ b, w b ∂ν := mul_pos (Real.exp_pos _) hpos
  refine h1.trans_le ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hw.const_mul _) (integrable_tilt hw hθm hθ t) ?_
  filter_upwards [hw0, hθ] with b h2 h3
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h2
  have : |t * θ b| ≤ |t| * B := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  linarith [neg_abs_le (t * θ b)]

lemma hasDerivAt_log_tilt (hw : Integrable w ν) (hw0 : ∀ᵐ b ∂ν, 0 ≤ w b) (hpos : 0 < ∫ b, w b ∂ν)
    (hθm : AEStronglyMeasurable θ ν) (hθ : ∀ᵐ b ∂ν, |θ b| ≤ B) (t : ℝ) :
    Integrable (fun b => θ b * (w b * Real.exp (t * θ b))) ν ∧
    HasDerivAt (fun t => Real.log (∫ b, w b * Real.exp (t * θ b) ∂ν))
      ((∫ b, θ b * (w b * Real.exp (t * θ b)) ∂ν) / ∫ b, w b * Real.exp (t * θ b) ∂ν) t := by
  have hBae : ∀ᵐ b ∂ν, 0 ≤ B := by filter_upwards [hθ] with b hb; exact (abs_nonneg _).trans hb
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := t)
    (F := fun t b => w b * Real.exp (t * θ b)) (F' := fun t b => θ b * (w b * Real.exp (t * θ b)))
    (s := Metric.ball t 1) (bound := fun b => B * Real.exp ((|t| + 1) * B) * w b)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (integrable_tilt hw hθm hθ s).aestronglyMeasurable)
    (integrable_tilt hw hθm hθ t)
    (hθm.mul (integrable_tilt hw hθm hθ t).aestronglyMeasurable) ?_ (hw.const_mul _) ?_
  · exact ⟨key.1, key.2.log (integral_tilt_pos hw hw0 hpos hθm hθ t).ne'⟩
  · filter_upwards [hw0, hθ, hBae] with b h1 h2 h3 s hs
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
      abs_of_pos (Real.exp_pos _)]
    have hs' : |s| ≤ |t| + 1 := by
      have := Metric.mem_ball.1 hs
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub s t
      linarith
    have h4 : Real.exp (s * θ b) ≤ Real.exp ((|t| + 1) * B) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul hs' h2 (abs_nonneg _) (by positivity)
    calc |θ b| * (w b * Real.exp (s * θ b)) ≤ B * (w b * Real.exp ((|t| + 1) * B)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 h1) (by positivity) h3
      _ = _ := by ring
  · refine Eventually.of_forall fun b s _ => ?_
    refine ((((hasDerivAt_id' s).mul_const (θ b)).exp).const_mul (w b)).congr_deriv ?_
    ring

/-- **Interaction bound.** -/
theorem interaction_integral {α R W θ0 : ℝ} (hR : 0 ≤ R) (hw : Integrable w ν)
    (hw' : Integrable w' ν) (hw0 : ∀ᵐ b ∂ν, 0 ≤ w b) (hpos : 0 < ∫ b, w b ∂ν)
    (hpos' : 0 < ∫ b, w' b ∂ν) (hθm : AEStronglyMeasurable θ ν)
    (hθ : ∀ᵐ b ∂ν, θ0 ≤ θ b ∧ θ b ≤ θ0 + W)
    (h1 : ∀ᵐ b ∂ν, Real.exp α * w b ≤ w' b ∧ w' b ≤ Real.exp (α + R) * w b) :
    |(Real.log (∫ b, w' b * Real.exp (θ b) ∂ν) - Real.log (∫ b, w' b ∂ν))
      - (Real.log (∫ b, w b * Real.exp (θ b) ∂ν) - Real.log (∫ b, w b ∂ν))| ≤ W * R / 4 := by
  have hθB : ∀ᵐ b ∂ν, |θ b| ≤ |θ0| + |θ0 + W| := by
    filter_upwards [hθ] with b hb
    rw [abs_le]; constructor
    · linarith [neg_abs_le θ0, abs_nonneg (θ0 + W), hb.1]
    · linarith [le_abs_self (θ0 + W), abs_nonneg θ0, hb.2]
  have hw0' : ∀ᵐ b ∂ν, 0 ≤ w' b := by
    filter_upwards [hw0, h1] with b h2 h3
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h3.1
  have hd := hasDerivAt_log_tilt hw hw0 hpos hθm hθB
  have hd' := hasDerivAt_log_tilt hw' hw0' hpos' hθm hθB
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => Real.log (∫ b, w' b * Real.exp (t * θ b) ∂ν)
      - Real.log (∫ b, w b * Real.exp (t * θ b) ∂ν))
    (fun t _ => ((hd' t).2.sub (hd t).2).hasDerivWithinAt) (C := W * R / 4) (fun t _ => ?_)
  · simp only [one_mul, zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  · rw [Real.norm_eq_abs]
    refine mean_shift (l := θ0) (D := W) (α := α) hR (integrable_tilt hw hθm hθB t)
      (integrable_tilt hw' hθm hθB t) (hd t).1 (hd' t).1 (integral_tilt_pos hw hw0 hpos hθm hθB t)
      (integral_tilt_pos hw' hw0' hpos' hθm hθB t) ?_ hθ ?_
    · filter_upwards [hw0] with b hb; exact mul_nonneg hb (Real.exp_pos _).le
    · filter_upwards [h1] with b hb
      have he := (Real.exp_pos (t * θ b)).le
      constructor
      · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb.1 he
      · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb.2 he

/-- The logarithm of an integral of positive weights moves by at most the change of the weights. -/
lemma log_integral_mono {δ1 δ2 : ℝ} (hw : Integrable w ν) (hw' : Integrable w' ν)
    (hpos : 0 < ∫ b, w b ∂ν)
    (h1 : ∀ᵐ b ∂ν, Real.exp δ1 * w b ≤ w' b ∧ w' b ≤ Real.exp δ2 * w b) :
    δ1 ≤ Real.log (∫ b, w' b ∂ν) - Real.log (∫ b, w b ∂ν) ∧
      Real.log (∫ b, w' b ∂ν) - Real.log (∫ b, w b ∂ν) ≤ δ2 := by
  have a1 : Real.exp δ1 * ∫ b, w b ∂ν ≤ ∫ b, w' b ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hw.const_mul _) hw' ?_
    filter_upwards [h1] with b hb using hb.1
  have a2 : ∫ b, w' b ∂ν ≤ Real.exp δ2 * ∫ b, w b ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_ae hw' (hw.const_mul _) ?_
    filter_upwards [h1] with b hb using hb.2
  have hpos' : 0 < ∫ b, w' b ∂ν := (mul_pos (Real.exp_pos _) hpos).trans_le a1
  have b1 := Real.log_le_log (mul_pos (Real.exp_pos _) hpos) a1
  have b2 := Real.log_le_log hpos' a2
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at b1 b2
  constructor <;> linarith

end OR02
