import OR01Main

/-!
# O-R01, explicit uniqueness thresholds from a range of marginal utilities

Known public spending. If marginal utility stays between `m` and `m + h` on the consumption set, the
curvature enters only through `h`, and the weights of the contraction telescope. This gives

* `h (exp (κ m D size / 4) - 1) < m`  ⇒  exactly one equilibrium,
* `κ h D size < 4` (case `m = 0`, any curvature) ⇒ exactly one equilibrium,
* CRRA: `γ log (hi / lo) < - log (1 - exp (- κ D size / 4))` ⇒ exactly one equilibrium.
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

namespace Economy

variable {E : Economy ι X S}

/-- The slope of `u` between any two points of `C` lies between `m` and `m + h`. -/
def SlopeRange (u : ℝ → ℝ) (m h : ℝ) (C : Set ℝ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≤ c' → m * (c' - c) ≤ u c' - u c ∧ u c' - u c ≤ (m + h) * (c' - c)

lemma SlopeRange.nearLinear {u : ℝ → ℝ} {m h : ℝ} {C : Set ℝ} (hu : SlopeRange u m h C) :
    NearLinear u m h C := by
  intro c hc c' hc'
  unfold bend
  rcases le_total c c' with hcc | hcc
  · have := hu c hc c' hc' hcc
    rw [abs_sub_comm c c', abs_of_nonneg (sub_nonneg.2 hcc), abs_le]
    constructor <;> nlinarith [this.1, this.2]
  · have := hu c' hc' c hc hcc
    rw [abs_of_nonneg (sub_nonneg.2 hcc), abs_le]
    constructor <;> nlinarith [this.1, this.2]

/-- slope bounds from a derivative -/
lemma slopeRange_of_deriv {u u' : ℝ → ℝ} {m h lo hi : ℝ}
    (hd : ∀ c ∈ Set.Icc lo hi, HasDerivAt u (u' c) c)
    (hb : ∀ c ∈ Set.Icc lo hi, m ≤ u' c ∧ u' c ≤ m + h) :
    SlopeRange u m h (Set.Icc lo hi) := by
  intro c hc c' hc' hcc
  rcases hcc.eq_or_lt with rfl | hlt
  · simp
  have hsub : Set.Icc c c' ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hc.1 hc'.2
  obtain ⟨t, ht, hte⟩ := exists_hasDerivAt_eq_slope u u' hlt
    (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hsub (Set.Ioo_subset_Icc_self hs)))
  have h2 := hb t (hsub (Set.Ioo_subset_Icc_self ht))
  have h3 : 0 < c' - c := sub_pos.2 hlt
  have h4 : u c' - u c = u' t * (c' - c) := by rw [hte]; field_simp
  rw [h4]
  exact ⟨mul_le_mul_of_nonneg_right h2.1 h3.le, mul_le_mul_of_nonneg_right h2.2 h3.le⟩

variable {κ m h : ℝ} {u : ℝ → ℝ} {C : Set ℝ} {p p' : ι → ℝ}

lemma cons_sub (x : X) (j : ι) :
    E.cons p' x j - E.cons p x j = E.revenue p' j - E.revenue p j := by
  unfold cons; ring

/-- Bound on the reaction of log weights when spending is known. -/
lemma shift_osc_slope (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hm : 0 ≤ m) (hu : SlopeRange u m h C)
    (hC : ∀ x j, E.cons p x j ∈ C) (hC' : ∀ x j, E.cons p' x j ∈ C)
    (hg : ∀ x x', E.g x = E.g x') (k : ι) (x x' : X) (j j' : ι)
    (hj : j ∈ E.accept k) (hj' : j' ∈ E.accept k) :
    E.shift κ u p p' (x, j) - E.shift κ u p p' (x', j')
      ≤ κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
        + κ * h * ∑ i, |E.inc i| * |p' i - p i| := by
  have hc : ∀ q i, E.val u q x' i = E.val u q x i := fun q i => by
    unfold val cons; rw [hg x' x]
  set S := ∑ i, |E.inc i| * |p' i - p i| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => by positivity
  set r := E.revenue p' j - E.revenue p j with hr
  set r' := E.revenue p' j' - E.revenue p j' with hr'
  have b1 : r - r' ≤ E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k :=
    E.revenue_diff_le_beyond p p' hj hj'
  have b2 : r - r' ≤ S := E.revenue_diff_le p p' j j'
  have b3 := abs_le.1 (E.abs_revenue_sub_le p p' j)
  have b4 := abs_le.1 (E.abs_revenue_sub_le p p' j')
  rw [← hr, ← hS] at b3
  rw [← hr', ← hS] at b4
  -- change of utility at a choice, in terms of the change of revenue
  have key : ∀ i, let ρ := E.revenue p' i - E.revenue p i
      m * ρ + min 0 (h * ρ) ≤ u (E.cons p' x i) - u (E.cons p x i) ∧
        u (E.cons p' x i) - u (E.cons p x i) ≤ m * ρ + max 0 (h * ρ) := by
    intro i ρ
    have e : E.cons p' x i - E.cons p x i = ρ := cons_sub x i
    rcases le_total (E.cons p x i) (E.cons p' x i) with hle | hle
    · have hρ : 0 ≤ ρ := by rw [← e]; linarith
      have := hu _ (hC x i) _ (hC' x i) hle
      rw [e] at this
      rw [min_eq_left (mul_nonneg hh hρ), max_eq_right (mul_nonneg hh hρ)]
      constructor <;> nlinarith [this.1, this.2]
    · have hρ : ρ ≤ 0 := by rw [← e]; linarith
      have := hu _ (hC' x i) _ (hC x i) hle
      have e' : E.cons p x i - E.cons p' x i = -ρ := by rw [← e]; ring
      rw [e'] at this
      rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh hρ),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh hρ)]
      constructor <;> nlinarith [this.1, this.2]
  have k1 := (key j).2
  have k2 := (key j').1
  simp only [← hr, ← hr'] at k1 k2
  have k3 : max 0 (h * r) - min 0 (h * r') ≤ h * S := by
    rcases le_total 0 r with h1 | h1 <;> rcases le_total 0 r' with h2 | h2
    · rw [max_eq_right (mul_nonneg hh h1), min_eq_left (mul_nonneg hh h2)]
      nlinarith [b3.2]
    · rw [max_eq_right (mul_nonneg hh h1), min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh h2)]
      nlinarith
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh h1), min_eq_left (mul_nonneg hh h2)]
      nlinarith
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh h1),
        min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh h2)]
      nlinarith [b4.1]
  have k4 : m * (r - r') ≤ m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k :=
    mul_le_mul_of_nonneg_left b1 hm
  have k5 : (u (E.cons p' x j) - u (E.cons p x j)) - (u (E.cons p' x j') - u (E.cons p x j'))
      ≤ m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k + h * S := by linarith
  have k6 := mul_le_mul_of_nonneg_left k5 hκ
  unfold shift
  simp only [hc]
  unfold val
  linarith

/-- **Theorem A, sharper form for known spending.** Marginal utility between `m` and `m + h`. -/
theorem existsUnique_slope [Nonempty ι] {l D : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hu : SlopeRange u m h C) (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : κ * h * D / 4 * E.mass (κ * m * D / 4) < 1) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 :=
  existsUnique_of_shift hκ hm (hu.nearLinear.continuousOn hh) hQ hC
    (fun p hp p' hp' k x x' j j' hj hj' =>
      shift_osc_slope hκ hh hm hu (hC p hp) (hC p' hp') hg k x x' j j' hj hj') hsmall

/-- **Product form.** `h (∏ (1 + κ m D |inc k| / 4) - 1) < m` is enough, where the product runs over
the increments whose bid is executed at two or more debt levels. With two debt levels this is the
sharp condition `κ h D n₀ < 4`; with `n` debt levels it is a polynomial of degree at most `n` in
`κ m D`. -/
theorem existsUnique_slope_prod [Nonempty ι] {l D : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h)
    (hu : SlopeRange u m h C) (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : h * (∏ k ∈ E.inner, (1 + κ * m * D / 4 * |E.inc k|) - 1) < m) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  have hD : 0 ≤ D := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι); linarith [(hQ j).1, (hQ j).2]
  refine existsUnique_slope hκ hm.le hh hu hg hQ hC ?_
  have h1 := mul_le_mul_of_nonneg_left (E.mul_mass_le_prod (a := κ * m * D / 4) (by positivity)) hh
  have h2 : κ * h * D / 4 * E.mass (κ * m * D / 4) * m < 1 * m := by linarith
  exact lt_of_mul_lt_mul_right h2 hm.le

/-- `h (exp (κ m D size / 4) - 1) < m` is enough. -/
theorem existsUnique_slope_exp [Nonempty ι] {l D : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h)
    (hu : SlopeRange u m h C) (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : h * (Real.exp (κ * m * D * E.size / 4) - 1) < m) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  have hD : 0 ≤ D := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι); linarith [(hQ j).1, (hQ j).2]
  refine existsUnique_slope hκ hm.le hh hu hg hQ hC ?_
  have h1 := mul_le_mul_of_nonneg_left (E.mul_mass_le (a := κ * m * D / 4) (by positivity)) hh
  rw [show κ * m * D / 4 * E.size = κ * m * D * E.size / 4 by ring] at h1
  have h2 : κ * h * D / 4 * E.mass (κ * m * D / 4) * m < 1 * m := by linarith
  exact lt_of_mul_lt_mul_right h2 hm.le

/-- **Large noise.** If marginal utility is at most `h` and `κ h D size < 4` there is exactly one
equilibrium, whatever the curvature of the utility function. -/
theorem existsUnique_large_noise [Nonempty ι] {l D : ℝ} (hκ : 0 ≤ κ) (hh : 0 ≤ h)
    (hu : SlopeRange u 0 h C) (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : κ * h * D * E.size < 4) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  refine existsUnique_slope hκ le_rfl hh hu hg hQ hC ?_
  rw [mul_zero, zero_mul, zero_div]
  have hD : 0 ≤ D := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι); linarith [(hQ j).1, (hQ j).2]
  have := mul_le_mul_of_nonneg_left E.mass_zero_le (by positivity : 0 ≤ κ * h * D / 4)
  linarith

end Economy

end OR01
