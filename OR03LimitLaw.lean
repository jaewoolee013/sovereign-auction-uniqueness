import OR03Spec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! An alternative fixed law with positive probability in every open subinterval.
The government observes the *same* private draw X on every grid. The shock is
an upper semicontinuous function of the quantity b. This is not an iid array
of independent alternatives. -/
namespace OR03.Full
noncomputable section

def eps (x b : ℝ) : ℝ := (if b ≤ x then 2 * (b - x) else -100) - 33/200

/-- 1/2 Uniform[0,10] + 1/2 point mass at 10. Applied to integrable functions only. -/
def expect (f : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..10, f x)/20 + f 10 /2

def F (c : ℝ) : ℝ := 1217/100 - 4/5 * (5 + (100 - c^2)/40) +
  1/2 * ((10-c)/2 + (10-c)^2/40)

lemma expect_normalized : expect (fun _ => 1) = 1 := by
  norm_num [expect, intervalIntegral.integral_const]

lemma F_eight : F 8 = 8 := by norm_num [F]

lemma F_residual (c : ℝ) : F c - c = (8 - c) * (496 - 13 * c) / 400 := by
  unfold F; ring

end
end OR03.Full
