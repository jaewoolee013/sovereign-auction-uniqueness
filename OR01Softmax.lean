import OR01Defs

/-!
# O-R01, weighted averages with exponential weights

`cov_bound`, `avg_lip` and `interaction_bound`: all with the sharp constant `1/4`.
-/

open Finset

namespace OR01

variable {α : Type*}

/-- Popoviciu: the variance of a variable with range at most `D` is at most `D^2/4`. -/
lemma var_bound (s : Finset α) (p q : α → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    {a D : ℝ} (hq : ∀ i ∈ s, a ≤ q i ∧ q i ≤ a + D) :
    ∑ i ∈ s, p i * (q i - ∑ j ∈ s, p j * q j) ^ 2 ≤ D ^ 2 / 4 := by
  set m := ∑ j ∈ s, p j * q j with hm
  have h2 : ∑ i ∈ s, p i * (q i - m) ^ 2 = ∑ i ∈ s, p i * (q i) ^ 2 - m ^ 2 := by
    have : ∀ i ∈ s, p i * (q i - m) ^ 2 = p i * (q i) ^ 2 - 2 * m * (p i * q i) + m ^ 2 * p i := by
      intro i _; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, ← hm]
    ring
  have h3 : ∑ i ∈ s, p i * (q i) ^ 2 ≤ (2 * a + D) * m - a * (a + D) := by
    have : ∀ i ∈ s, p i * (q i) ^ 2 ≤ (2 * a + D) * (p i * q i) - a * (a + D) * p i := by
      intro i hi
      have := mul_nonneg (hp i hi) (mul_nonneg (sub_nonneg.2 (hq i hi).1) (sub_nonneg.2 (hq i hi).2))
      nlinarith
    calc _ ≤ ∑ i ∈ s, ((2 * a + D) * (p i * q i) - a * (a + D) * p i) := sum_le_sum this
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, ← hm]; ring
  rw [h2]
  nlinarith [sq_nonneg (2 * m - (2 * a + D))]

lemma exists_interval {s : Finset α} (hs : s.Nonempty) (q : α → ℝ) {D : ℝ}
    (hq : ∀ i ∈ s, ∀ j ∈ s, q i - q j ≤ D) : ∃ a, ∀ i ∈ s, a ≤ q i ∧ q i ≤ a + D := by
  obtain ⟨i0, hi0, hmin⟩ := s.exists_min_image q hs
  exact ⟨q i0, fun i hi => ⟨hmin i hi, by linarith [hq i hi i0 hi0]⟩⟩

lemma cov_bound {s : Finset α} (hs : s.Nonempty) (p q r : α → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h1 : ∑ i ∈ s, p i = 1) {D W : ℝ}
    (hq : ∀ i ∈ s, ∀ j ∈ s, q i - q j ≤ D) (hr : ∀ i ∈ s, ∀ j ∈ s, r i - r j ≤ W) :
    |∑ i ∈ s, p i * (q i * r i) - (∑ i ∈ s, p i * q i) * ∑ i ∈ s, p i * r i| ≤ D * W / 4 := by
  obtain ⟨i0, hi0⟩ := hs
  have hD : 0 ≤ D := by simpa using hq i0 hi0 i0 hi0
  have hW : 0 ≤ W := by simpa using hr i0 hi0 i0 hi0
  obtain ⟨a, ha⟩ := exists_interval ⟨i0, hi0⟩ q hq
  obtain ⟨b, hb⟩ := exists_interval ⟨i0, hi0⟩ r hr
  set mq := ∑ i ∈ s, p i * q i with hmq
  set mr := ∑ i ∈ s, p i * r i with hmr
  have key : ∑ i ∈ s, p i * (q i * r i) - mq * mr
      = ∑ i ∈ s, (Real.sqrt (p i) * (q i - mq)) * (Real.sqrt (p i) * (r i - mr)) := by
    have : ∀ i ∈ s, (Real.sqrt (p i) * (q i - mq)) * (Real.sqrt (p i) * (r i - mr))
        = p i * (q i * r i) - mr * (p i * q i) - mq * (p i * r i) + mq * mr * p i := by
      intro i hi
      have := Real.mul_self_sqrt (hp i hi)
      calc _ = (Real.sqrt (p i) * Real.sqrt (p i)) * ((q i - mq) * (r i - mr)) := by ring
        _ = _ := by rw [this]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, h1, ← hmq, ← hmr]
    ring
  have hsq : ∀ (f : α → ℝ) (m : ℝ), ∑ i ∈ s, (Real.sqrt (p i) * (f i - m)) ^ 2
      = ∑ i ∈ s, p i * (f i - m) ^ 2 := by
    intro f m
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hp i hi)]
  rw [key]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (∑ i ∈ s, (Real.sqrt (p i) * (q i - mq)) ^ 2)
        * ∑ i ∈ s, (Real.sqrt (p i) * (r i - mr)) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (D ^ 2 / 4) * (W ^ 2 / 4) := by
        rw [hsq, hsq]
        exact mul_le_mul (var_bound s p q hp h1 ha) (var_bound s p r hp h1 hb)
          (sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The weighted average of `q` with weights `a`. -/
noncomputable def avg (s : Finset α) (a q : α → ℝ) : ℝ := (∑ i ∈ s, a i * q i) / ∑ i ∈ s, a i

lemma avg_mem {s : Finset α} (hs : s.Nonempty) (a q : α → ℝ) (ha : ∀ i ∈ s, 0 < a i) {l h : ℝ}
    (hq : ∀ i ∈ s, l ≤ q i ∧ q i ≤ h) : l ≤ avg s a q ∧ avg s a q ≤ h := by
  have hpos : 0 < ∑ i ∈ s, a i := sum_pos ha hs
  unfold avg
  constructor
  · rw [le_div_iff₀ hpos, mul_sum]
    exact sum_le_sum fun i hi => by nlinarith [ha i hi, (hq i hi).1]
  · rw [div_le_iff₀ hpos, mul_sum]
    exact sum_le_sum fun i hi => by nlinarith [ha i hi, (hq i hi).2]

lemma hasDerivAt_expsum (s : Finset α) (a r c : α → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ s, a i * Real.exp (t * r i) * c i)
      (∑ i ∈ s, a i * Real.exp (t * r i) * (c i * r i)) t := by
  have : ∀ i ∈ s, HasDerivAt (fun t => a i * Real.exp (t * r i) * c i)
      (a i * Real.exp (t * r i) * (c i * r i)) t := by
    intro i _
    have h1 : HasDerivAt (fun t : ℝ => t * r i) (r i) t := by
      simpa using (hasDerivAt_id t).mul_const (r i)
    have h2 := ((h1.exp).const_mul (a i)).mul_const (c i)
    convert h2 using 1; ring
  exact HasDerivAt.fun_sum this

/-- Changing the log weights by `r` moves the average of `q` by at most
`range q * range r / 4`. -/
lemma avg_lip {s : Finset α} (hs : s.Nonempty) (a q r : α → ℝ) (ha : ∀ i ∈ s, 0 < a i) {D W : ℝ}
    (hq : ∀ i ∈ s, ∀ j ∈ s, q i - q j ≤ D) (hr : ∀ i ∈ s, ∀ j ∈ s, r i - r j ≤ W) :
    |avg s (fun i => a i * Real.exp (r i)) q - avg s a q| ≤ D * W / 4 := by
  set φ : ℝ → ℝ := fun t => (∑ i ∈ s, a i * Real.exp (t * r i) * q i)
    / ∑ i ∈ s, a i * Real.exp (t * r i) * 1 with hφ
  have hpos : ∀ t, 0 < ∑ i ∈ s, a i * Real.exp (t * r i) * 1 := fun t =>
    sum_pos (fun i hi => by have := ha i hi; positivity) hs
  have hder : ∀ t, HasDerivAt φ
      (((∑ i ∈ s, a i * Real.exp (t * r i) * (q i * r i)) * (∑ i ∈ s, a i * Real.exp (t * r i) * 1)
        - (∑ i ∈ s, a i * Real.exp (t * r i) * q i)
          * ∑ i ∈ s, a i * Real.exp (t * r i) * (1 * r i))
        / (∑ i ∈ s, a i * Real.exp (t * r i) * 1) ^ 2) t := fun t =>
    (hasDerivAt_expsum s a r q t).div (hasDerivAt_expsum s a r (fun _ => 1) t) (hpos t).ne'
  have hbd : ∀ t, |(((∑ i ∈ s, a i * Real.exp (t * r i) * (q i * r i))
        * (∑ i ∈ s, a i * Real.exp (t * r i) * 1)
        - (∑ i ∈ s, a i * Real.exp (t * r i) * q i)
          * ∑ i ∈ s, a i * Real.exp (t * r i) * (1 * r i))
        / (∑ i ∈ s, a i * Real.exp (t * r i) * 1) ^ 2)| ≤ D * W / 4 := by
    intro t
    set Z := ∑ i ∈ s, a i * Real.exp (t * r i) * 1 with hZ
    have hZp : 0 < Z := hpos t
    have hc := cov_bound hs (fun i => a i * Real.exp (t * r i) / Z) q r
      (fun i hi => by have := ha i hi; positivity)
      (by rw [← sum_div, div_eq_one_iff_eq hZp.ne', hZ]; simp) hq hr
    convert hc using 2
    have e1 : ∑ i ∈ s, a i * Real.exp (t * r i) / Z * (q i * r i)
        = (∑ i ∈ s, a i * Real.exp (t * r i) * (q i * r i)) / Z := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ s, a i * Real.exp (t * r i) / Z * q i
        = (∑ i ∈ s, a i * Real.exp (t * r i) * q i) / Z := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    have e3 : ∑ i ∈ s, a i * Real.exp (t * r i) / Z * r i
        = (∑ i ∈ s, a i * Real.exp (t * r i) * (1 * r i)) / Z := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3]
    field_simp
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := φ) (f' := fun t => (((∑ i ∈ s, a i * Real.exp (t * r i) * (q i * r i))
        * (∑ i ∈ s, a i * Real.exp (t * r i) * 1)
        - (∑ i ∈ s, a i * Real.exp (t * r i) * q i)
          * ∑ i ∈ s, a i * Real.exp (t * r i) * (1 * r i))
        / (∑ i ∈ s, a i * Real.exp (t * r i) * 1) ^ 2)) (C := D * W / 4)
    (fun t _ => (hder t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hbd t)
  have h1 : φ 1 = avg s (fun i => a i * Real.exp (r i)) q := by simp [hφ, avg]
  have h0 : φ 0 = avg s a q := by simp [hφ, avg]
  rw [h1, h0] at hmvt
  simpa using hmvt

/-- Two changes of log weights interact by at most a quarter of the product of their ranges. -/
lemma interaction_bound {s : Finset α} (hs : s.Nonempty) (a r θ : α → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    {W T : ℝ} (hr : ∀ i ∈ s, ∀ j ∈ s, r i - r j ≤ W) (hθ : ∀ i ∈ s, ∀ j ∈ s, θ i - θ j ≤ T) :
    |(Real.log (∑ i ∈ s, a i * Real.exp (r i) * Real.exp (θ i))
        - Real.log (∑ i ∈ s, a i * Real.exp (r i)))
      - (Real.log (∑ i ∈ s, a i * Real.exp (θ i)) - Real.log (∑ i ∈ s, a i))| ≤ T * W / 4 := by
  set A : ℝ → ℝ := fun t => ∑ i ∈ s, a i * Real.exp (r i) * Real.exp (t * θ i) * 1
  set B : ℝ → ℝ := fun t => ∑ i ∈ s, a i * Real.exp (t * θ i) * 1
  have hA : ∀ t, 0 < A t := fun t =>
    sum_pos (fun i hi => by have := ha i hi; positivity) hs
  have hB : ∀ t, 0 < B t := fun t =>
    sum_pos (fun i hi => by have := ha i hi; positivity) hs
  have hdA : ∀ t, HasDerivAt A
      (∑ i ∈ s, a i * Real.exp (r i) * Real.exp (t * θ i) * (1 * θ i)) t := fun t =>
    hasDerivAt_expsum s (fun i => a i * Real.exp (r i)) θ (fun _ => 1) t
  have hdB : ∀ t, HasDerivAt B (∑ i ∈ s, a i * Real.exp (t * θ i) * (1 * θ i)) t := fun t =>
    hasDerivAt_expsum s a θ (fun _ => 1) t
  have hder : ∀ t, HasDerivAt (fun t => Real.log (A t) - Real.log (B t))
      ((∑ i ∈ s, a i * Real.exp (r i) * Real.exp (t * θ i) * (1 * θ i)) / A t
        - (∑ i ∈ s, a i * Real.exp (t * θ i) * (1 * θ i)) / B t) t := fun t =>
    ((hdA t).log (hA t).ne').sub ((hdB t).log (hB t).ne')
  have hbd : ∀ t, |(∑ i ∈ s, a i * Real.exp (r i) * Real.exp (t * θ i) * (1 * θ i)) / A t
        - (∑ i ∈ s, a i * Real.exp (t * θ i) * (1 * θ i)) / B t| ≤ T * W / 4 := by
    intro t
    have := avg_lip hs (fun i => a i * Real.exp (t * θ i)) θ r
      (fun i hi => by have := ha i hi; positivity) hθ hr
    convert this using 3
    · simp only [avg, A]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · exact sum_congr rfl fun i _ => by ring
    · simp only [avg, B]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · exact sum_congr rfl fun i _ => by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => Real.log (A t) - Real.log (B t))
    (f' := fun t => (∑ i ∈ s, a i * Real.exp (r i) * Real.exp (t * θ i) * (1 * θ i)) / A t
        - (∑ i ∈ s, a i * Real.exp (t * θ i) * (1 * θ i)) / B t) (C := T * W / 4)
    (fun t _ => (hder t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hbd t)
  rw [Real.norm_eq_abs] at hmvt
  convert hmvt using 2
  simp only [A, B, one_mul, zero_mul, Real.exp_zero, mul_one]
  ring

/-- If all log weights move by at most `R`, so does the log of their sum. -/
lemma log_sum_lip {s : Finset α} (hs : s.Nonempty) (a r : α → ℝ) (ha : ∀ i ∈ s, 0 < a i) {R : ℝ}
    (hr : ∀ i ∈ s, |r i| ≤ R) :
    |Real.log (∑ i ∈ s, a i * Real.exp (r i)) - Real.log (∑ i ∈ s, a i)| ≤ R := by
  have h0 : 0 < ∑ i ∈ s, a i := sum_pos ha hs
  have h1 : 0 < ∑ i ∈ s, a i * Real.exp (r i) :=
    sum_pos (fun i hi => mul_pos (ha i hi) (Real.exp_pos _)) hs
  rw [abs_le]
  constructor
  · have : Real.exp (-R) * ∑ i ∈ s, a i ≤ ∑ i ∈ s, a i * Real.exp (r i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hr i hi)).1) (ha i hi).le
    have := Real.log_le_log (by positivity) this
    rw [Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp] at this
    linarith
  · have : ∑ i ∈ s, a i * Real.exp (r i) ≤ Real.exp R * ∑ i ∈ s, a i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm (Real.exp R)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hr i hi)).2) (ha i hi).le
    have := Real.log_le_log h1 this
    rw [Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp] at this
    linarith

end OR01
