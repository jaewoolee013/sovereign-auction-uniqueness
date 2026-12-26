import OR02Smooth

/-!
# O-R02, tools for long-term debt in the infinite-horizon model

Bounds for one auction when a share `1 - λ` of the debt does not mature, so that the government may
also buy back, and for the expected discounted value of the bond after the auction.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

section one

variable {E : Economy ι X S} {T N : ℝ} (h0 : 0 ≤ 1 - E.lam) (h1 : 1 - E.lam ≤ 1)
  (hd : ∀ j, 0 ≤ E.debt j ∧ E.debt j ≤ T) (hb : 0 ≤ E.b0 ∧ E.b0 ≤ T)

include h0 h1 hd hb in
lemma long_size : ∑ k, |E.inc k| ≤ T := by
  have := E.size_le (a := 0) (b := T) hd ⟨mul_nonneg h0 hb.1, by nlinarith [hb.1, hb.2]⟩
  rw [sub_zero] at this; exact this

include h0 h1 hd hb in
lemma long_rev_abs {p : ι → ℝ} (hN : 0 ≤ N) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ N) (j : ι) :
    |E.revenue p j| ≤ N * T := by
  have h2 := E.abs_revenue_sub_le 0 p j
  have h3 : E.revenue 0 j = 0 := by unfold Economy.revenue; simp
  rw [h3, sub_zero] at h2
  refine h2.trans ((sum_le_sum fun k _ => ?_).trans ((mul_sum _ _ N).symm.le.trans
    (mul_le_mul_of_nonneg_left (long_size h0 h1 hd hb) hN)))
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Pi.zero_apply, sub_zero, abs_of_nonneg (hp k).1]; exact (hp k).2

include h0 h1 hd hb in
lemma long_rev_close {p p' : ι → ℝ} {w : ℝ} (hw : 0 ≤ w) (hp : ∀ k, |p k - p' k| ≤ w) (j : ι) :
    |E.revenue p j - E.revenue p' j| ≤ w * T := by
  refine (E.abs_revenue_sub_le p' p j).trans ((sum_le_sum fun k _ => ?_).trans ((mul_sum _ _ w).symm.le.trans
    (mul_le_mul_of_nonneg_left (long_size h0 h1 hd hb) hw)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hp k) (abs_nonneg _)

end one

/-! ### Expected discounted value of the bond after the auction -/

section after

variable [Nonempty ι]

/-- Expected discounted value of a unit of debt after the auction at the bids `p`. -/
noncomputable def after (E : Economy ι X S) (κ : ℝ) (u : ℝ → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ x, E.μ x * ∑ j, logit κ (E.val u p x) j * (E.δ * E.EQ j)

lemma logit_sum (κ : ℝ) (v : ι → ℝ) : ∑ j, logit κ v j = 1 := by
  have hZ : 0 < ∑ i, Real.exp (κ * v i) := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  show ∑ j, Real.exp (κ * v j) / _ = 1
  rw [← sum_div]; exact div_self hZ.ne'

lemma mean_mem {α : Type*} [Fintype α] {w f : α → ℝ} {lo hi : ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hf : ∀ i, lo ≤ f i ∧ f i ≤ hi) : lo ≤ ∑ i, w i * f i ∧ ∑ i, w i * f i ≤ hi := by
  constructor
  · calc lo = ∑ i, w i * lo := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (h0 i)
  · calc _ ≤ ∑ i, w i * hi := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (h0 i)
      _ = hi := by rw [← sum_mul, h1, one_mul]

lemma after_mem {E : Economy ι X S} {κ : ℝ} {u : ℝ → ℝ} {p : ι → ℝ} {lo hi : ℝ}
    (hf : ∀ j, lo ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ hi) : lo ≤ after E κ u p ∧ after E κ u p ≤ hi :=
  mean_mem (fun x => (E.μ_pos x).le) E.μ_sum fun x =>
    mean_mem (fun j => (logit_pos κ _ j).le) (logit_sum κ _) hf

lemma after_close {E E' : Economy ι X S} {κ w R D : ℝ} (hκ : 0 ≤ κ) {u : ℝ → ℝ} {p p' : ι → ℝ}
    (hμ : E.μ = E'.μ) (hv : ∀ x j, |E.val u p x j - E'.val u p' x j| ≤ w)
    (hR : ∀ i j, E.δ * E.EQ i - E.δ * E.EQ j ≤ R) (hD : ∀ j, |E.δ * E.EQ j - E'.δ * E'.EQ j| ≤ D) :
    |after E κ u p - after E' κ u p'| ≤ R * (κ * w) / 2 + D := by
  have h1 : after E κ u p - after E' κ u p' = ∑ x, E.μ x *
      (∑ j, logit κ (E.val u p x) j * (E.δ * E.EQ j) - ∑ j, logit κ (E'.val u p' x) j * (E'.δ * E'.EQ j)) := by
    unfold after
    rw [← hμ, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => (mul_sub _ _ _).symm
  rw [h1]
  refine mean_abs (fun x => (E.μ_pos x).le) E.μ_sum fun x => ?_
  have ha : ∀ (v f : ι → ℝ), ∑ j, logit κ v j * f j = avg univ (logit κ v) f := fun v f => by
    unfold avg; rw [logit_sum, div_one]
  obtain ⟨c, hc, hcv⟩ := logit_factor hκ (hv x)
  rw [ha, ha]
  have h2 := avg_lip univ_nonempty (logit κ (E'.val u p' x)) (fun j => E.δ * E.EQ j)
    (fun j => κ * (E.val u p x j - E'.val u p' x j) + c) (fun j _ => logit_pos κ _ j) (D := R) (W := 2 * (κ * w))
    (fun i _ j _ => hR i j) (fun i _ j _ => by
      have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (hv x i)).2 hκ
      have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (hv x j)).1 hκ
      linarith)
  have h3 : (fun j => logit κ (E'.val u p' x) j * Real.exp (κ * (E.val u p x j - E'.val u p' x j) + c))
      = logit κ (E.val u p x) := funext fun j => (hcv j).symm
  rw [h3] at h2
  have h4 := avg_diff univ_nonempty (logit κ (E'.val u p' x)) (fun j => E.δ * E.EQ j)
    (fun j => E'.δ * E'.EQ j) (fun j _ => logit_pos κ _ j) (fun j _ => hD j)
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ R * (2 * (κ * w)) / 4 + D := add_le_add h2 h4
    _ = _ := by ring

end after

lemma clipN_close {N : ℝ} (x y : ℝ) : |max 0 (min N x) - max 0 (min N y)| ≤ |x - y| := by
  rw [max_comm 0, max_comm 0, min_comm N x, min_comm N y]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max x N y N).trans ?_)
  simp

end OR02
