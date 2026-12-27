import OR03TimingFixed

/-! Uniform continuation-value bounds and strict margins. No deterministic limit is taken. -/

open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

variable {M : Measure Shock} [IsProbabilityMeasure M]

lemma rep_error (a c : ℝ) (ε : Shock) :
    |rep a c ε - max a c| ≤ mass ε := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [add_sub_cancel_left, mass]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

lemma emax_error (hM : FiniteMom M) (a c : ℝ) :
    |emax M a c - max a c| ≤ K M := by
  have hh : (∫ _ : Shock, max a c ∂M) = max a c := by simp
  unfold emax
  rw [← hh, ← integral_sub (emax_integrable hM _ _) (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono ((emax_integrable hM _ _).sub (integrable_const _)).abs
    (mass_int hM) (rep_error a c)

lemma surplus_error (hM : FiniteMom M) (seen : Bool) (d a c : ℝ) :
    |surplus M seen d a c - max d (max a c)| ≤ K M := by
  unfold surplus
  split_ifs
  · have hh : (∫ _ : Shock, max d (max a c) ∂M) = max d (max a c) := by simp
    rw [← hh, ← integral_sub (int_post hM _ _ _) (integrable_const _)]
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono ((int_post hM _ _ _).sub (integrable_const _)).abs
      (mass_int hM) fun ε => ?_
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simpa using mass_nn ε) (rep_error a c ε))
  · exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simpa using (K_nn (M := M))) (emax_error hM a c))

variable {b : ℝ} {u : ℝ → ℝ}

/-- A uniform condition on the primitive utility, with the given income and debt ceiling. -/
def LinearBand (b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Icc 1 (1 + 2 * b), |u c - (c - 1)| ≤ b / 1000

lemma outside_bounds (hb : 0 < b) (hu : LinearBand b u) :
    (0 ≤ outside b u 0 ∧ outside b u 0 ≤ b / 100) ∧
    (3 * b / 5 ≤ outside b u 1 ∧ outside b u 1 ≤ 61 * b / 100) := by
  have hy := abs_le.mp (hu (b+1) ⟨by linarith, by linarith⟩)
  simp only [outside, cost, β, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num]
  simp only [div_div_eq_mul_div]
  constructor <;> constructor <;> linarith

lemma step_zero (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) (seen : Bool) {t : ℝ} (ht : t ∈ band) :
    dist (0 : Val) (step M seen b u t 0) ≤ 5 * b / 2 := by
  have nn : 0 ≤ 5 * b / 2 := by positivity
  refine (dist_pi_le_iff nn).2 fun s => (dist_pi_le_iff nn).2 fun i => ?_
  rw [Real.dist_eq, Pi.zero_apply, Pi.zero_apply, zero_sub, abs_neg]
  have d : 0 ≤ outside b u s ∧ outside b u s ≤ b := by
    obtain ⟨⟨d0,d0'⟩,⟨d1,d1'⟩⟩ := outside_bounds hb hu
    fin_cases s
    · exact ⟨d0, d0'.trans (by linarith)⟩
    · exact ⟨le_trans (by positivity) d1, d1'.trans (by linarith)⟩
  have a : v0 b u 0 i ≤ 2 * b + b / 1000 := by
    have h := (abs_le.mp (hu _ (amount hb ht i).1)).2
    simp only [v0, Pi.zero_apply, add_zero, zero_div, mul_zero]
    linarith [(amount hb ht i).1.2]
  have c : v1 b u t 0 i ≤ 2 * b + b / 1000 := by
    have h := (abs_le.mp (hu _ (amount hb ht i).2)).2
    simp only [v1, Pi.zero_apply, add_zero, zero_div, mul_zero]
    linarith [(amount hb ht i).2.2]
  have k := abs_le.mp (surplus_error hM seen (outside b u s) (v0 b u 0 i) (v1 b u t 0 i))
  have f : 0 ≤ max (outside b u s) (max (v0 b u 0 i) (v1 b u t 0 i)) :=
    le_trans d.1 (le_max_left _ _)
  have g : max (outside b u s) (max (v0 b u 0 i) (v1 b u t 0 i)) ≤ 2 * b + b / 1000 :=
    max_le (by linarith [d.2]) (max_le a c)
  unfold step
  rw [abs_le]
  constructor <;> linarith

lemma val_bound (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) (seen : Bool) {t : ℝ} (ht : t ∈ band) (s i : I) :
    |valAt hM seen b u t s i| ≤ 3 * b := by
  have hd : dist (0 : Val) (valAt hM seen b u t) ≤
      dist (0 : Val) (step M seen b u t 0) / (1 - β) :=
    (step_contract hM seen b u t).dist_fixedPoint_le 0
  have hv := value_dist 0 (valAt hM seen b u t) s i
  rw [Pi.zero_apply, Pi.zero_apply, zero_sub, abs_neg] at hv
  rw [le_div_iff₀ (show 0 < 1 - β by norm_num [β])] at hd
  unfold β at hd
  linarith [step_zero hM hb hK hu seen ht]

lemma score_bounds (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) (seen : Bool) {t : ℝ} (ht : t ∈ band) (i : I) :
    |v0 b u (valAt hM seen b u t) i - (b - ![0,b] i)| ≤ 31 * b / 1000 ∧
    |v1 b u t (valAt hM seen b u t) i - (b - ![0,b] i + t*b)| ≤ 31 * b / 1000 := by
  have h j k := abs_le.mp (val_bound hM hb hK hu seen ht j k)
  constructor
  · have h0 := abs_le.mp (hu _ (amount hb ht i).1)
    unfold v0 β
    rw [abs_le]
    constructor <;> linarith [h 0 0, h 1 0]
  · have h1 := abs_le.mp (hu _ (amount hb ht i).2)
    unfold v1 β
    rw [abs_le]
    constructor <;> linarith [h 0 1, h 1 1]

end OR03.Timing
