import OR03ExtraLimitPrice

/-! Integrate the contribution of each default threshold separately.
The atom at 10 contributes to expected revenue even when that last rank is free. -/
open MeasureTheory
namespace OR03.Full.Extra.Third
open ContinuousDebt
noncomputable section

lemma cash_zero (c : ℝ) : cash c 0 = 0 := by simp [cash]

lemma cost_int {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 10) :
    (∫ t in (0:ℝ)..10, (20-t) * A a t) = 150 - a^2 / 2 := by
  have ci : Continuous (fun t => (20-t) * A a t) :=
    (continuous_const.sub continuous_id').mul (aCont ha.2)
  have left : (∫ t in (0:ℝ)..a, (20-t) * A a t) = ∫ _t in (0:ℝ)..a, (20-a) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha.1]
    intro t ht
    have hp : 0 < 20 - t := by linarith [ht.2,ha.2]
    simp only [A, min_eq_left ht.2]
    field_simp
  have right : (∫ t in a..10, (20-t) * A a t) = ∫ t in a..10, (20-t) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha.2.le]
    intro t ht
    simp only [A, min_eq_right ht.1, div_self (show 20-a ≠ 0 by linarith [ha.2]), mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci.intervalIntegrable 0 a)
    (ci.intervalIntegrable a 10), left,right,intervalIntegral.integral_const,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

lemma prefix_pays (c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in Set.Ioc 0 b, rate c t = cash c b :=
  (intervalIntegral.integral_of_le hb).symm

variable {c : ℝ} (hc : c ∈ Set.Icc (4:ℝ) (43/10))
include hc
lemma prefix_best {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10)
    {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Set.Ioc (0:ℝ) 10)
    (hv : volume.real S = b) :
    (∫ t in S, rate c t) ≤ cash c b := by
  let T := Set.Ioc (0:ℝ) b
  let g := fun t => rate c t - rate c b
  have ts : T ⊆ Set.Icc (0:ℝ) 10 := fun _ hx => ⟨hx.1.le, hx.2.trans hb.2⟩
  have ss : S ⊆ Set.Icc (0:ℝ) 10 := hs.trans Set.Ioc_subset_Icc_self
  have gi : IntegrableOn g (Set.Icc (0:ℝ) 10) :=
    ((continuousRate hc).sub continuous_const).integrableOn_Icc
  have he : S.indicator g ≤ T.indicator g := by
    intro t
    by_cases hS : t ∈ S
    · rw [Set.indicator_of_mem hS]
      by_cases hT : t ∈ T
      · rw [Set.indicator_of_mem hT]
      · rw [Set.indicator_of_notMem hT]
        have hbt : b ≤ t := le_of_not_ge (fun ht => hT ⟨(hs hS).1, ht⟩)
        exact sub_nonpos.mpr (antiRate hc hbt)
    · rw [Set.indicator_of_notMem hS]
      by_cases hT : t ∈ T
      · rw [Set.indicator_of_mem hT]
        exact sub_nonneg.mpr (antiRate hc hT.2)
      · rw [Set.indicator_of_notMem hT]
  have h : (∫ t in S, g t) ≤ ∫ t in T, g t := by
    rw [← integral_indicator hm, ← integral_indicator (show MeasurableSet T from measurableSet_Ioc)]
    exact integral_mono ((integrable_indicator_iff hm).mpr (gi.mono_set ss))
      ((integrable_indicator_iff measurableSet_Ioc).mpr (gi.mono_set ts)) he
  have aux : ∀ A ⊆ Set.Icc (0:ℝ) 10,
      (∫ t in A, g t) = (∫ t in A, rate c t) - volume.real A * rate c b := by
    intro A ha
    unfold g
    rw [integral_sub ((continuousRate hc).integrableOn_Icc.mono_set ha)
      (continuous_const.integrableOn_Icc.mono_set ha), setIntegral_const, smul_eq_mul]
  rw [aux _ ss, aux _ ts, hv, show T = Set.Ioc (0:ℝ) b from rfl, prefix_size hb.1,
    prefix_pays c hb.1] at h
  linarith



lemma rev_deriv (b : ℝ) : HasDerivAt (cash c) (rate c b) b :=
  intervalIntegral.integral_hasDerivAt_right ((continuousRate hc).intervalIntegrable _ _)
    ((continuousRate hc).stronglyMeasurableAtFilter _ _) (continuousRate hc).continuousAt

lemma rev_cont : Continuous (cash c) :=
  continuous_iff_continuousAt.mpr fun x => (rev_deriv hc x).continuousAt

lemma rev_bounds {a b : ℝ} (hab : a ≤ b) :
    0 ≤ cash c b - cash c a ∧ cash c b - cash c a ≤ 4/5 * (b - a) := by
  have hi := (continuousRate hc).intervalIntegrable (μ:=volume) a b
  have he : cash c a + (∫ t in a..b, rate c t) = cash c b :=
    intervalIntegral.integral_add_adjacent_intervals ((continuousRate hc).intervalIntegrable _ _) hi
  have lo := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c:=(0:ℝ)))
    hi (fun x _ => (rateBounds hc x).1)
  have up := intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const (c:=(4:ℝ)/5))
    (fun x _ => (rateBounds hc x).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo up
  constructor <;> linarith

/-- Integration by parts bills every accepted unit once, retaining the atom at the cap. -/
lemma weighted_cash :
    expect (cash c) = (∫ t in (0:ℝ)..10, (20 - t) * rate c t) /20 := by
  have du : ∀ t : ℝ, HasDerivAt (fun x => 20 - x) (-1) t := by
    intro t
    simpa using (hasDerivAt_id' t).const_sub 20
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=10)
    (u:=fun t => 20 - t) (u':=fun _ => -1) (v:=cash c) (v':=rate c)
    (fun x _ => du x) (fun x _ => rev_deriv hc x) intervalIntegrable_const
    ((continuousRate hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, cash_zero] at h
  unfold expect
  linarith

lemma expect_cash : expect (cash c) =
    6 - 2/5 * (15/2 - c^2/40) - 2/5 * (15/2 - (c+4)^2/40) := by
  have ci : Continuous (fun t : ℝ => 20 - t) := by fun_prop
  obtain ⟨hl,hu⟩ := thresholds hc
  have hi := (ci.const_mul (4/5)).intervalIntegrable (μ:=volume) 0 10
  have hj : IntervalIntegrable (fun t => 2/5 * ((20-t)*A c t)) volume 0 10 := ((ci.mul (aCont hl.2)).const_mul (2/5)).intervalIntegrable (μ:=volume) 0 10
  have hk : IntervalIntegrable (fun t => 2/5 * ((20-t)*A (c+4) t)) volume 0 10 := ((ci.mul (aCont hu.2)).const_mul (2/5)).intervalIntegrable (μ:=volume) 0 10
  have e : (fun t => (20-t) * rate c t) = (fun t =>
      4/5 * (20-t) - 2/5 * ((20-t)*A c t) - 2/5 * ((20-t)*A (c+4) t)) := by
    funext t; rw [rateEq]; ring
  rw [weighted_cash hc,e,
    intervalIntegral.integral_sub (f:=fun t => 4/5 * (20-t) - 2/5 * ((20-t)*A c t))
      (hi.sub hj) hk, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,cost_int hl,cost_int hu,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring
end
end OR03.Full.Extra.Third
