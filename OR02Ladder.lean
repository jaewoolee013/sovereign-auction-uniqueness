import OR02Rough

/-!
# O-R02, the order of the curvature threshold for every even number of debt levels

Corrected version of Proposition 6.5 of O-R01, with a design that is explicit for every `N`. Unit
increments, logarithmic utility, bond values `1, …, 1, 1/2`, equal choice probabilities at the
design point. Consumption is computed downwards from the top debt level, so equilibria are the
solutions of one scalar equation. The slope of that equation at the design point converges to
`1 + 2 * (-1) ^ (N - 1)`.

Positions are counted from the top: position `0` is the largest debt level.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

/-- Consumption at position `i` and the sum of the choice weights of the positions before `i`, as
functions of consumption `z` at the top debt level. -/
noncomputable def lad (κ : ℝ) (V : ℕ → ℝ) (z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (z, 0)
  | i + 1 => ((lad κ V z i).1 - (1 - Real.exp (κ * (Real.log z + V 0)) /
      (2 * ((lad κ V z i).2 + Real.exp (κ * (Real.log (lad κ V z i).1 + V i))))),
      (lad κ V z i).2 + Real.exp (κ * (Real.log (lad κ V z i).1 + V i)))

/-- Choice weight of position `i`. -/
noncomputable def ladW (κ : ℝ) (V : ℕ → ℝ) (z : ℝ) (i : ℕ) : ℝ :=
  Real.exp (κ * (Real.log (lad κ V z i).1 + V i))

/-- Bid for the increment that leads to position `i`. -/
noncomputable def ladP (κ : ℝ) (V : ℕ → ℝ) (z : ℝ) (i : ℕ) : ℝ :=
  1 - ladW κ V z 0 / (2 * (lad κ V z (i + 1)).2)

section

variable (κ : ℝ) (V : ℕ → ℝ) (z : ℝ)

lemma ladW_pos (i : ℕ) : 0 < ladW κ V z i := Real.exp_pos _

lemma lad_snd (i : ℕ) : (lad κ V z i).2 = ∑ l ∈ range i, ladW κ V z l := by
  induction i with
  | zero => simp [lad]
  | succ i ih => rw [sum_range_succ, ← ih]; rfl

lemma lad_fst (i : ℕ) : (lad κ V z (i + 1)).1 = (lad κ V z i).1 - ladP κ V z i := rfl

lemma ladW_le (i : ℕ) : ladW κ V z 0 ≤ (lad κ V z (i + 1)).2 := by
  rw [lad_snd]
  exact single_le_sum (f := ladW κ V z) (fun l _ => (ladW_pos κ V z l).le) (mem_range.2 (Nat.succ_pos i))

lemma ladP_mem (i : ℕ) : 1 / 2 ≤ ladP κ V z i ∧ ladP κ V z i ≤ 1 := by
  have h1 := ladW_pos κ V z 0
  have h2 := ladW_le κ V z i
  have h3 : 0 < (lad κ V z (i + 1)).2 := h1.trans_le h2
  unfold ladP
  constructor
  · have : ladW κ V z 0 / (2 * (lad κ V z (i + 1)).2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  · have : 0 ≤ ladW κ V z 0 / (2 * (lad κ V z (i + 1)).2) := by positivity
    linarith

lemma lad_range (i : ℕ) : z - i ≤ (lad κ V z i).1 ∧ (lad κ V z i).1 ≤ z - i / 2 := by
  induction i with
  | zero => simp [lad]
  | succ i ih =>
    have := ladP_mem κ V z i
    rw [lad_fst]; push_cast
    constructor <;> linarith [ih.1, ih.2, this.1, this.2]

/-- Consumption at the bottom position plus all bids. -/
lemma lad_sum (i j : ℕ) : (lad κ V z i).1 = (lad κ V z (i + j)).1 + ∑ l ∈ range j, ladP κ V z (i + l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := lad_fst κ V z (i + j)
    rw [ih, sum_range_succ, show i + (j + 1) = i + j + 1 from rfl, h]; ring

end

lemma continuousOn_lad (κ : ℝ) (V : ℕ → ℝ) (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    ContinuousOn (fun z => (lad κ V z i).1) (Set.Ioi (n : ℝ)) ∧
      ContinuousOn (fun z => (lad κ V z i).2) (Set.Ioi (n : ℝ)) := by
  have hz : ContinuousOn (fun z : ℝ => Real.exp (κ * (Real.log z + V 0))) (Set.Ioi (n : ℝ)) := by
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((Real.continuousOn_log.mono fun z hz => ?_).add continuousOn_const))
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (this.trans_lt hz).ne'
  induction i with
  | zero => exact ⟨continuousOn_id, continuousOn_const⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hw : ContinuousOn (fun z => ladW κ V z i) (Set.Ioi (n : ℝ)) := by
      refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((h1.log fun z hz => ?_).add continuousOn_const))
      have h3 := (lad_range κ V z i).1
      have h4 : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
      have h5 : (n : ℝ) < z := hz
      linarith
    have hs : ContinuousOn (fun z => (lad κ V z (i + 1)).2) (Set.Ioi (n : ℝ)) := h2.add hw
    refine ⟨?_, hs⟩
    refine h1.sub (continuousOn_const.sub (hz.div (continuousOn_const.mul hs) fun z _ => ?_))
    exact (mul_pos two_pos ((ladW_pos κ V z 0).trans_le (ladW_le κ V z i))).ne'

/-! ### The design point -/

/-- Sum of the first `i` bids at the design point. -/
noncomputable def ladR (i : ℕ) : ℝ := ∑ l ∈ range i, (1 - 1 / (2 * ((l : ℝ) + 1)))

/-- Consumption at position `i` at the design point of an economy with `N` levels and income `Y`. -/
noncomputable def ladC (N : ℕ) (Y : ℝ) (i : ℕ) : ℝ := Y + ladR N - ladR i

lemma ladR_succ (i : ℕ) : ladR (i + 1) = ladR i + (1 - 1 / (2 * ((i : ℝ) + 1))) := sum_range_succ _ _

lemma ladR_range (i : ℕ) : 0 ≤ ladR i ∧ ladR i ≤ i := by
  induction i with
  | zero => simp [ladR]
  | succ i ih =>
    rw [ladR_succ]; push_cast
    have h1 : 0 ≤ 1 / (2 * ((i : ℝ) + 1)) := by positivity
    have h2 : 1 / (2 * ((i : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    constructor <;> linarith [ih.1, ih.2]

/-- Continuation values that equalise the choice probabilities at the design point. -/
noncomputable def ladV (N : ℕ) (Y : ℝ) (i : ℕ) : ℝ := -Real.log (ladC N Y i)

lemma ladC_pos {N : ℕ} {Y : ℝ} (hY : (N : ℝ) + 1 ≤ Y) {i : ℕ} (hi : i ≤ N) : 0 < ladC N Y i := by
  have h1 := (ladR_range N).1; have h2 := (ladR_range i).2
  have h3 : (i : ℝ) ≤ N := by exact_mod_cast hi
  unfold ladC; linarith

/-- At the design point the recursion returns the design. -/
lemma lad_design (N : ℕ) (Y : ℝ) (κ : ℝ) {i : ℕ} (hi : i ≤ N) :
    lad κ (ladV N Y) (ladC N Y 0) i = (ladC N Y i, (i : ℝ)) := by
  induction i with
  | zero => simp [lad]
  | succ i ih =>
    have h := ih (by omega)
    have w0 : Real.exp (κ * (Real.log (ladC N Y 0) + ladV N Y 0)) = 1 := by
      unfold ladV; rw [add_neg_cancel, mul_zero, Real.exp_zero]
    have wi : Real.exp (κ * (Real.log (ladC N Y i) + ladV N Y i)) = 1 := by
      unfold ladV; rw [add_neg_cancel, mul_zero, Real.exp_zero]
    show (_, _) = _
    rw [h, w0, wi]
    refine Prod.ext ?_ ?_
    · show ladC N Y i - _ = ladC N Y (i + 1)
      unfold ladC; rw [ladR_succ]; ring
    · push_cast; ring

/-- Derivatives of consumption and of the weight sums at the design point. -/
noncomputable def ladD (κ : ℝ) (C : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | i + 1 => ((ladD κ C i).1 - (((ladD κ C i).2 + κ * (ladD κ C i).1 / C i) - ((i : ℝ) + 1) * (κ / C 0)) /
      (2 * ((i : ℝ) + 1) ^ 2), (ladD κ C i).2 + κ * (ladD κ C i).1 / C i)

lemma hasDerivAt_lad {N : ℕ} {Y : ℝ} (hY : (N : ℝ) + 1 ≤ Y) (κ : ℝ) {i : ℕ} (hi : i ≤ N) :
    HasDerivAt (fun z => (lad κ (ladV N Y) z i).1) (ladD κ (ladC N Y) i).1 (ladC N Y 0) ∧
      HasDerivAt (fun z => (lad κ (ladV N Y) z i).2) (ladD κ (ladC N Y) i).2 (ladC N Y 0) := by
  induction i with
  | zero => exact ⟨hasDerivAt_id' _, hasDerivAt_const _ _⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hd := lad_design N Y κ (i := i) (by omega)
    have hC := ladC_pos hY (i := i) (by omega)
    have hC0 := ladC_pos hY (i := 0) (by omega)
    have w0 : Real.exp (κ * (Real.log (ladC N Y 0) + ladV N Y 0)) = 1 := by
      unfold ladV; rw [add_neg_cancel, mul_zero, Real.exp_zero]
    have hz : HasDerivAt (fun z => Real.exp (κ * (Real.log z + ladV N Y 0))) (κ / ladC N Y 0)
        (ladC N Y 0) := by
      have h := ((((Real.hasDerivAt_log hC0.ne').add_const (ladV N Y 0)).const_mul κ).exp)
      refine h.congr_deriv ?_
      rw [w0]; ring
    have hw : HasDerivAt (fun z => Real.exp (κ * (Real.log (lad κ (ladV N Y) z i).1 + ladV N Y i)))
        (κ * (ladD κ (ladC N Y) i).1 / ladC N Y i) (ladC N Y 0) := by
      have hne : (lad κ (ladV N Y) (ladC N Y 0) i).1 ≠ 0 := by rw [hd]; exact hC.ne'
      have h := ((((h1.log hne).add_const (ladV N Y i)).const_mul κ).exp)
      refine h.congr_deriv ?_
      rw [hd]
      have wi : Real.exp (κ * (Real.log (ladC N Y i) + ladV N Y i)) = 1 := by
        unfold ladV; rw [add_neg_cancel, mul_zero, Real.exp_zero]
      simp only [wi]; ring
    have hs := h2.add hw
    have hval : (lad κ (ladV N Y) (ladC N Y 0) (i + 1)).2 = (i : ℝ) + 1 := by
      rw [lad_design N Y κ hi]; push_cast; ring
    refine ⟨?_, hs⟩
    have hne : 2 * (lad κ (ladV N Y) (ladC N Y 0) (i + 1)).2 ≠ 0 := by rw [hval]; positivity
    have h := h1.sub ((hz.div (hs.const_mul 2) hne).const_sub 1)
    refine h.congr_deriv ?_
    have hval' : (lad κ (ladV N Y) (ladC N Y 0) i).2
        + Real.exp (κ * (Real.log (lad κ (ladV N Y) (ladC N Y 0) i).1 + ladV N Y i)) = (i : ℝ) + 1 := hval
    show _ = (ladD κ (ladC N Y) i).1 - _
    simp only [Pi.add_apply, hval', w0]
    field_simp
    ring

/-! ### The limit of the slope -/

/-- Limits of the scaled deviations of the derivatives from one. -/
noncomputable def ladL (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => -((2 * ladL a i + if i = 1 then 1 / a else 0) / (2 * ((i : ℝ) + 1) ^ 2))

lemma ladL_closed (a : ℝ) (i : ℕ) :
    ladL a (i + 2) = -((-1) ^ i / (2 * a * ((i + 2).factorial : ℝ) ^ 2)) := by
  induction i with
  | zero =>
    simp [ladL, Nat.factorial]
    by_cases ha : a = 0
    · simp [ha]
    · field_simp; norm_num
  | succ i ih =>
    rw [show i + 1 + 2 = (i + 2) + 1 from rfl, ladL, ih, ite_eq_right (by omega), Nat.factorial_succ (i + 2)]
    have h1 : ((i + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : ((i : ℝ) + 2 + 1) ≠ 0 := by positivity
    by_cases ha : a = 0
    · simp [ha]
    · push_cast; rw [pow_succ]; field_simp; ring

lemma ladD_snd (κ : ℝ) (C : ℕ → ℝ) (i : ℕ) :
    (ladD κ C i).2 = ∑ l ∈ range i, κ * (ladD κ C l).1 / C l := by
  induction i with
  | zero => simp [ladD]
  | succ i ih => rw [sum_range_succ, ← ih]; rfl

lemma ladD_fst (κ : ℝ) (C : ℕ → ℝ) (i : ℕ) :
    (ladD κ C (i + 1)).1 - 1 = ((ladD κ C i).1 - 1)
      - (∑ l ∈ range (i + 1), (κ * (ladD κ C l).1 / C l - κ / C 0)) / (2 * ((i : ℝ) + 1) ^ 2) := by
  have h : (ladD κ C (i + 1)).1 = (ladD κ C i).1 - ((ladD κ C (i + 1)).2
      - ((i : ℝ) + 1) * (κ / C 0)) / (2 * ((i : ℝ) + 1) ^ 2) := rfl
  rw [h, ladD_snd, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- Income as a function of the stakes. -/
noncomputable def ladY (N : ℕ) (a t : ℝ) : ℝ := a * t ^ (N - 1)

lemma tendsto_ladY {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) : Tendsto (ladY N a) atTop atTop :=
  (tendsto_pow_atTop (by omega)).const_mul_atTop ha

/-- The scaled deviation at position `i` converges. -/
lemma tendsto_ladD {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    Tendsto (fun t : ℝ => ((ladD (2 * t * ladY N a t) (ladC N (ladY N a t)) i).1 - 1) * (t ^ N / t ^ i))
      atTop (𝓝 (ladL a i)) := by
  have hY := tendsto_ladY hN ha
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- consumption relative to income
  have hC : ∀ l, Tendsto (fun t => ladY N a t / ladC N (ladY N a t) l) atTop (𝓝 1) := by
    intro l
    have h1 : Tendsto (fun t => 1 + (ladR N - ladR l) * (ladY N a t)⁻¹) atTop (𝓝 (1 + (ladR N - ladR l) * 0)) :=
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hY).const_mul _)
    rw [mul_zero, add_zero] at h1
    have h2 := h1.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [hY.eventually_gt_atTop 0] with t ht
    unfold ladC
    rw [← div_eq_mul_inv, ← inv_div]
    field_simp
    ring
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · simp [ladD, ladL]
    -- the terms of the sum
    have hterm : ∀ l ≤ i, Tendsto (fun t : ℝ => (2 * t * ladY N a t
        * (ladD (2 * t * ladY N a t) (ladC N (ladY N a t)) l).1 / ladC N (ladY N a t) l
        - 2 * t * ladY N a t / ladC N (ladY N a t) 0) * (t ^ N / t ^ (l + 1))) atTop
        (𝓝 (2 * ladL a l + if l = 1 then 1 / a else 0)) := by
      intro l hl
      have h1 := ((hC l).mul (ih l (by omega))).const_mul 2
      have hg : Tendsto (fun t : ℝ => 2 * ladR l / a * (t / t ^ l)) atTop
          (𝓝 (if l = 1 then 1 / a else 0)) := by
        rcases l with _ | _ | l
        · simp [ladR]
        · have h3 : 2 * ladR 1 / a = 1 / a := by simp [ladR]; norm_num
          simp only [zero_add, ite_true, pow_one]
          refine (tendsto_const_nhds (x := 1 / a)).congr' ?_
          filter_upwards [eventually_gt_atTop 0] with t ht
          rw [h3, div_self ht.ne', mul_one]
        · have h3 : Tendsto (fun t : ℝ => 2 * ladR (l + 1 + 1) / a * (t⁻¹ ^ (l + 1))) atTop
              (𝓝 (2 * ladR (l + 1 + 1) / a * (0 ^ (l + 1)))) := (hinv.pow _).const_mul _
          rw [zero_pow (by omega), mul_zero] at h3
          rw [ite_eq_right (by omega)]
          refine h3.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with t ht
          congr 1
          rw [inv_pow, pow_succ t (l + 1)]
          field_simp
      have h2 := (((hC l).mul (hC 0)).mul hg)
      have h4 := h1.add h2
      simp only [one_mul] at h4
      refine h4.congr' ?_
      filter_upwards [hY.eventually_ge_atTop ((N : ℝ) + 1 + l), eventually_gt_atTop 0] with t ht ht0
      have hYp : 0 < ladY N a t := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        linarith
      have c0 : 0 < ladC N (ladY N a t) 0 := ladC_pos (by
        have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        linarith) (Nat.zero_le N)
      have cl : 0 < ladC N (ladY N a t) l := by
        have := (ladR_range N).1; have := (ladR_range l).2
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        unfold ladC; linarith
      have hdiff : ladC N (ladY N a t) 0 = ladC N (ladY N a t) l + ladR l := by
        unfold ladC; simp [ladR]
      have hpow : ladR l / a * (t / t ^ l) = t * ladR l / ladY N a t * (t ^ N / t ^ (l + 1)) := by
        have hs : t ^ N = t ^ (N - 1) * t := by rw [← pow_succ]; congr 1; omega
        unfold ladY
        rw [hs, pow_succ]; field_simp
      set D := (ladD (2 * t * ladY N a t) (ladC N (ladY N a t)) l).1
      set y := ladY N a t
      set c := ladC N y l
      set b := ladC N y 0
      have e1 : 2 * ladR l / a * (t / t ^ l) = 2 * (t * ladR l / y * (t ^ N / t ^ (l + 1))) := by
        rw [← hpow]; ring
      rw [e1, hdiff]
      have hb : 0 < c + ladR l := by rw [← hdiff]; exact c0
      rw [pow_succ]
      field_simp
      ring
    have hsum : Tendsto (fun t : ℝ => (∑ l ∈ range (i + 1), (2 * t * ladY N a t
        * (ladD (2 * t * ladY N a t) (ladC N (ladY N a t)) l).1 / ladC N (ladY N a t) l
        - 2 * t * ladY N a t / ladC N (ladY N a t) 0)) * (t ^ N / t ^ (i + 1))) atTop
        (𝓝 (2 * ladL a i + if i = 1 then 1 / a else 0)) := by
      simp_rw [sum_mul]
      rw [show (2 * ladL a i + if i = 1 then 1 / a else 0)
        = ∑ l ∈ range (i + 1), if l = i then (2 * ladL a i + if i = 1 then 1 / a else 0) else 0 by
          simp]
      refine tendsto_finsetSum _ fun l hl => ?_
      have hl' : l ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hl)
      by_cases h : l = i
      · subst h; rw [ite_eq_left rfl]; exact hterm l le_rfl
      · rw [ite_eq_right h]
        have h1 := (hterm l hl').mul (hinv.pow (i - l))
        rw [zero_pow (by omega), mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [mul_assoc]
        congr 1
        rw [show i + 1 = (l + 1) + (i - l) by omega, pow_add t (l + 1), inv_pow]
        field_simp
    have h1 := ((ih i (by omega)).mul hinv).sub (hsum.div_const (2 * ((i : ℝ) + 1) ^ 2))
    rw [mul_zero, zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hs : t ^ N / t ^ (i + 1) = t ^ N / t ^ i * t⁻¹ := by rw [pow_succ]; field_simp
    rw [ladD_fst, hs]; ring

/-- **Slope at the design point.** For `N ≥ 2` levels the slope of the scalar equation converges to
`1 + 2 * (-1) ^ (N - 1)`; it is negative in the limit when `N` is even. -/
theorem tendsto_slope (n : ℕ) :
    Tendsto (fun t : ℝ => (ladD (2 * t * ladY (n + 2) (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) t)
      (ladC (n + 2) (ladY (n + 2) (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) t)) (n + 2)).1)
      atTop (𝓝 (1 + 2 * (-1) ^ (n + 1))) := by
  have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have h := tendsto_ladD (N := n + 2) (by omega) (a := 1 / (4 * ((n + 2).factorial : ℝ) ^ 2))
    (by positivity) (n + 2)
  have h2 := h.const_add 1
  have e : ladL (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) (n + 2) = 2 * (-1) ^ (n + 1) := by
    rw [ladL_closed, pow_succ]; field_simp; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [div_self (pow_pos ht _).ne']; ring

end OR02
