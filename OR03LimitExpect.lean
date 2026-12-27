import OR03LimitLaw

/-! Moments of the fixed mixture. Open, closed, and strict-tail probabilities
include the atom at 10 exactly when the relevant event includes 10. -/
open MeasureTheory
namespace OR03.Full
noncomputable section

variable {f g : ℝ → ℝ}

lemma expect_add (hf : IntervalIntegrable f volume 0 10)
    (hg : IntervalIntegrable g volume 0 10) :
    expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect; rw [intervalIntegral.integral_add hf hg]; ring

lemma expect_sub (hf : IntervalIntegrable f volume 0 10)
    (hg : IntervalIntegrable g volume 0 10) :
    expect (fun x => f x - g x) = expect f - expect g := by
  unfold expect; rw [intervalIntegral.integral_sub hf hg]; ring

lemma expect_mono (hf : IntervalIntegrable f volume 0 10)
    (hg : IntervalIntegrable g volume 0 10) (h : ∀ x ∈ Set.Icc (0:ℝ) 10, f x ≤ g x) :
    expect f ≤ expect g := by
  unfold expect
  linarith [intervalIntegral.integral_mono_on (by norm_num) hf hg h, h 10 (by simp)]

lemma expect_congr (h : ∀ x ∈ Set.Icc (0:ℝ) 10, f x = g x) : expect f = expect g := by
  have e : (∫ x in (0:ℝ)..10, f x) = ∫ x in (0:ℝ)..10, g x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num)]
    exact h
  unfold expect
  rw [e, h 10 (by simp)]

lemma expect_const_mul (a : ℝ) (f : ℝ → ℝ) :
    expect (fun x => a * f x) = a * expect f := by
  unfold expect; rw [intervalIntegral.integral_const_mul]; ring

lemma expect_const (a : ℝ) : expect (fun _ => a) = a := by
  unfold expect; rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma expect_id : expect (fun x => x) = 15/2 := by
  unfold expect; rw [integral_id]; norm_num

variable {c : ℝ}

lemma expect_strict (h0 : 0 ≤ c) (h1 : c < 10) (f : ℝ → ℝ) :
    expect (fun x => if c < x then f x else 0) =
      (∫ x in c..10, f x) /20 + f 10 /2 := by
  unfold expect
  have e : (fun x => if c < x then f x else 0) = (Set.Ioi c).indicator f := by
    funext x; simp [Set.indicator]
  rw [e, Set.indicator_of_mem (show (10:ℝ) ∈ Set.Ioi c from h1), intervalIntegral.integral_of_le (by norm_num),
    setIntegral_indicator measurableSet_Ioi, Set.Ioc_inter_Ioi, max_eq_right h0,
    intervalIntegral.integral_of_le h1.le]

lemma expect_gt (h0 : 0 ≤ c) (h1 : c < 10) :
    expect (fun x => if c < x then x else 0) = 5 + (100 - c^2)/40 := by
  rw [expect_strict h0 h1 (fun x => x), integral_id]
  ring

lemma expect_tail (h0 : 0 ≤ c) (h1 : c < 10) :
    expect (fun x => if c < x then 1 else 0) = (20-c)/20 := by
  rw [expect_strict h0 h1 (fun _ => 1), intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma expect_pos (h0 : 0 ≤ c) (h1 : c < 10) :
    expect (fun x => max (x-c) 0) = (10-c)/2 + (10-c)^2/40 := by
  have e : (fun x => max (x-c) 0) = (fun x => if c < x then x-c else 0) := by
    funext x
    split_ifs with h
    · exact max_eq_left (sub_nonneg.mpr h.le)
    · exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))
  rw [e, expect_strict h0 h1 (fun x => x - c),
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma expect_max (h0 : 0 ≤ c) (h1 : c < 10) :
    expect (fun x => max x c) = c + ((10-c)/2 + (10-c)^2/40) := by
  have e : (fun x => max x c) = fun x => c + max (x-c) 0 := by
    funext x
    rcases le_total c x with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  have hm : Continuous (fun x : ℝ => max (x-c) 0) := by fun_prop
  rw [e, expect_add intervalIntegrable_const (hm.intervalIntegrable _ _),
    expect_const, expect_pos h0 h1]

lemma open_mass {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 10) :
    expect ((Set.Ioo a b).indicator (fun _ => 1)) = (b - a)/20 := by
  have e : Set.Ioc (0 : ℝ) 10 ∩ Set.Ioo a b = Set.Ioo a b :=
    Set.inter_eq_right.mpr (fun _ hx => ⟨lt_of_le_of_lt h0 hx.1, hx.2.le.trans h1⟩)
  unfold expect
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioo, e,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab.le),
    Set.indicator_of_notMem (show (10:ℝ) ∉ Set.Ioo a b from fun h => (not_lt.mpr h1) h.2)]
  ring
end
end OR03.Full
