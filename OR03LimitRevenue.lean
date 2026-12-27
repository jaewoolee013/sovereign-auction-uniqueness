import OR03LimitQuote

/-! Cash earned by accepting the top b units of a continuum order book.
The no-improvement lemma covers *all* measurable subsets of the right volume,
even if the government were allowed to violate price priority. -/
open MeasureTheory
namespace OR03.Full.ContinuousDebt
noncomputable section

lemma prefix_size {b : ℝ} (hb : 0 ≤ b) :
    volume.real (Set.Ioc 0 b) = b := by
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left hb]

lemma prefix_pays (high : Bool) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in Set.Ioc 0 b, q high t = rev high b :=
  (intervalIntegral.integral_of_le hb).symm

lemma prefix_best (high : Bool) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10)
    {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Set.Ioc (0:ℝ) 10)
    (hv : volume.real S = b) :
    (∫ t in S, q high t) ≤ rev high b := by
  let T := Set.Ioc (0:ℝ) b
  let g := fun t => q high t - q high b
  have ts : T ⊆ Set.Icc (0:ℝ) 10 := fun _ hx => ⟨hx.1.le, hx.2.trans hb.2⟩
  have ss : S ⊆ Set.Icc (0:ℝ) 10 := hs.trans Set.Ioc_subset_Icc_self
  have gi : IntegrableOn g (Set.Icc (0:ℝ) 10) :=
    ((q_cont high).sub continuous_const).integrableOn_Icc
  have he : S.indicator g ≤ T.indicator g := by
    intro t
    by_cases hS : t ∈ S
    · rw [Set.indicator_of_mem hS]
      by_cases hT : t ∈ T
      · rw [Set.indicator_of_mem hT]
      · rw [Set.indicator_of_notMem hT]
        have hbt : b ≤ t := le_of_not_ge (fun ht => hT ⟨(hs hS).1, ht⟩)
        exact sub_nonpos.mpr (q_anti high hbt)
    · rw [Set.indicator_of_notMem hS]
      by_cases hT : t ∈ T
      · rw [Set.indicator_of_mem hT]
        exact sub_nonneg.mpr (q_anti high hT.2)
      · rw [Set.indicator_of_notMem hT]
  have h : (∫ t in S, g t) ≤ ∫ t in T, g t := by
    rw [← integral_indicator hm, ← integral_indicator (show MeasurableSet T from measurableSet_Ioc)]
    exact integral_mono ((integrable_indicator_iff hm).mpr (gi.mono_set ss))
      ((integrable_indicator_iff measurableSet_Ioc).mpr (gi.mono_set ts)) he
  have aux : ∀ A ⊆ Set.Icc (0:ℝ) 10,
      (∫ t in A, g t) = (∫ t in A, q high t) - volume.real A * q high b := by
    intro A ha
    unfold g
    rw [integral_sub ((q_cont high).integrableOn_Icc.mono_set ha)
      (continuous_const.integrableOn_Icc.mono_set ha), setIntegral_const, smul_eq_mul]
  rw [aux _ ss, aux _ ts, hv, show T = Set.Ioc (0:ℝ) b from rfl, prefix_size hb.1,
    prefix_pays high hb.1] at h
  linarith

lemma rev_zero (high : Bool) : rev high 0 = 0 := by simp [rev]

lemma rev_deriv (high : Bool) (b : ℝ) : HasDerivAt (rev high) (q high b) b :=
  intervalIntegral.integral_hasDerivAt_right ((q_cont high).intervalIntegrable _ _)
    ((q_cont high).stronglyMeasurableAtFilter _ _) (q_cont high).continuousAt

lemma rev_cont (high : Bool) : Continuous (rev high) :=
  continuous_iff_continuousAt.mpr fun x => (rev_deriv high x).continuousAt

lemma rev_bounds (high : Bool) {a b : ℝ} (hab : a ≤ b) :
    2/5 * (b - a) ≤ rev high b - rev high a ∧ rev high b - rev high a ≤ 4/5 * (b - a) := by
  have hi := (q_cont high).intervalIntegrable (μ:=volume) a b
  have he : rev high a + (∫ t in a..b, q high t) = rev high b :=
    intervalIntegral.integral_add_adjacent_intervals ((q_cont high).intervalIntegrable _ _) hi
  have lo := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c:=(2:ℝ)/5))
    hi (fun x _ => (q_bounds high x).1)
  have up := intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const (c:=(4:ℝ)/5))
    (fun x _ => (q_bounds high x).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo up
  constructor <;> linarith

/-- Integration by parts bills every accepted unit once, retaining the atom at the cap. -/
lemma weighted_cash (high : Bool) :
    expect (rev high) = (∫ t in (0:ℝ)..10, (20 - t) * q high t) /20 := by
  have du : ∀ t : ℝ, HasDerivAt (fun x => 20 - x) (-1) t := by
    intro t
    simpa using (hasDerivAt_id' t).const_sub 20
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=10)
    (u:=fun t => 20 - t) (u':=fun _ => -1) (v:=rev high) (v':=q high)
    (fun x _ => du x) (fun x _ => rev_deriv high x) intervalIntegrable_const
    ((q_cont high).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, rev_zero] at h
  unfold expect
  linarith

lemma affine (a b r s : ℝ) :
    (∫ t in a..b, (20 - t) * r - s) = (20 * (b-a) - (b^2-a^2)/2) * r - (b-a) * s := by
  have h : Continuous (fun t : ℝ => (20 - t) * r) := by fun_prop
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring

lemma expect_cash (high : Bool) :
    expect (rev high) = if high then 6 else 91/25 := by
  rw [weighted_cash]
  cases high
  · have a : Continuous (fun t => (20-t) * q false t) :=
      (continuous_const.sub continuous_id').mul (q_cont false)
    have lo : (∫ t in (0:ℝ)..8, (20 - t) * q false t) =
        ∫ t in (0:ℝ)..8, (20 - t) * (4/5) - 24/5 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      have hp : 0 < 20 - t := by linarith [ht.2]
      simp only [q, Bool.false_eq_true, ite_false, min_eq_left ht.2]
      field_simp
    have up : (∫ t in (8:ℝ)..10, (20 - t) * q false t) =
        ∫ t in (8:ℝ)..10, (20 - t) * (2/5) - 0 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      simp only [q_low _ ht.1, sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (a.intervalIntegrable 0 8)
      (a.intervalIntegrable 8 10), lo, up, affine, affine]
    norm_num
  · have h := affine 0 10 (4/5) 0
    simp only [sub_zero] at h
    simp only [q, ite_true]
    linarith

end
end OR03.Full.ContinuousDebt
