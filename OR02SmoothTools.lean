import OR02GridTools
import OR02Reentry

/-!
# O-R02, tools for the infinite-horizon model with random costs of default

Lipschitz bounds for one auction with one-period debt and private spending, and for the values and the
repayment probabilities that a random cost of default generates.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

/-! ### Revenue under one-period debt -/

section revenue

variable {E : Economy ι X S} (hl : E.lam = 1) (hb : ∀ j, 0 ≤ E.debt j)

include hl in
lemma one_resid : E.resid = 0 := by unfold Economy.resid; rw [hl]; ring

include hl hb in
lemma one_inc (k : ι) : 0 ≤ E.inc k := E.inc_nonneg (by rw [one_resid hl]; exact hb k)

include hl in
lemma one_sum (j : ι) : ∑ k ∈ univ.filter (fun k => j ∈ E.accept k), E.inc k = E.debt j := by
  have := E.market_clears j
  unfold Economy.quantity at this
  rw [this, hl]; ring

include hl hb in
lemma one_rev_mem {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (j : ι) :
    0 ≤ E.revenue p j ∧ E.revenue p j ≤ E.debt j := by
  unfold Economy.revenue
  refine ⟨sum_nonneg fun k _ => mul_nonneg (hp k).1 (one_inc hl hb k), ?_⟩
  rw [← one_sum hl j]
  exact sum_le_sum fun k _ => mul_le_of_le_one_left (one_inc hl hb k) (hp k).2

include hl hb in
lemma one_rev_close {p p' : ι → ℝ} {w : ℝ} (hp : ∀ k, |p k - p' k| ≤ w) (j : ι) :
    |E.revenue p j - E.revenue p' j| ≤ w * E.debt j := by
  unfold Economy.revenue
  rw [← sum_sub_distrib, ← one_sum hl j, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (one_inc hl hb k)]
  exact mul_le_mul_of_nonneg_right (hp k) (one_inc hl hb k)

end revenue

/-! ### Weighted averages -/

lemma avg_diff {α : Type*} {s : Finset α} (hs : s.Nonempty) (a q q' : α → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    {w : ℝ} (hq : ∀ i ∈ s, |q i - q' i| ≤ w) : |avg s a q - avg s a q'| ≤ w := by
  have h1 : avg s a q - avg s a q' = avg s a (fun i => q i - q' i) := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [h1, abs_le]
  exact avg_mem hs a _ ha fun i hi => abs_le.1 (hq i hi)

/-- Choice probabilities change by a bounded factor when all values change by at most `w`. -/
lemma logit_factor [Nonempty ι] {κ w : ℝ} (hκ : 0 ≤ κ) {v v' : ι → ℝ} (h : ∀ j, |v j - v' j| ≤ w) :
    ∃ c, |c| ≤ κ * w ∧ ∀ j, logit κ v j = logit κ v' j * Real.exp (κ * (v j - v' j) + c) := by
  have hZ : ∀ v : ι → ℝ, 0 < ∑ i, Real.exp (κ * v i) := fun v =>
    sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have key : ∀ v v' : ι → ℝ, (∀ j, |v j - v' j| ≤ w) →
      Real.log (∑ i, Real.exp (κ * v i)) ≤ κ * w + Real.log (∑ i, Real.exp (κ * v' i)) := by
    intro v v' h
    rw [← Real.log_exp (κ * w), ← Real.log_mul (Real.exp_pos _).ne' (hZ v').ne']
    refine Real.log_le_log (hZ v) ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (abs_le.1 (h i)).2 hκ
    linarith
  refine ⟨Real.log (∑ i, Real.exp (κ * v' i)) - Real.log (∑ i, Real.exp (κ * v i)), ?_, fun j => ?_⟩
  · have k1 := key v v' h
    have k2 := key v' v fun j => by rw [abs_sub_comm]; exact h j
    rw [abs_le]; constructor <;> linarith
  · have e : κ * (v j - v' j) + (Real.log (∑ i, Real.exp (κ * v' i)) - Real.log (∑ i, Real.exp (κ * v i)))
        = κ * v j - κ * v' j + (Real.log (∑ i, Real.exp (κ * v' i)) - Real.log (∑ i, Real.exp (κ * v i))) := by
      ring
    rw [e, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log (hZ v), Real.exp_log (hZ v')]
    show Real.exp (κ * v j) / _ = Real.exp (κ * v' j) / _ * _
    have := (hZ v).ne'; have := (hZ v').ne'; have := (Real.exp_pos (κ * v' j)).ne'
    field_simp

/-- Zero-profit bids move little when values move little, if the bond values are close together. -/
lemma bidMap_close [Nonempty ι] {E E' : Economy ι X S} {κ w R D : ℝ} (hκ : 0 ≤ κ) {u : ℝ → ℝ}
    {p p' : ι → ℝ} (hμ : E.μ = E'.μ) (hδ : E.δ = E'.δ) {k : ι} (hacc : E.accept k = E'.accept k)
    (hv : ∀ x j, |E.val u p x j - E'.val u p' x j| ≤ w)
    (hR : ∀ i j, E.δ * E.EQ i - E.δ * E.EQ j ≤ R) (hD : ∀ j, |E.δ * E.EQ j - E'.δ * E'.EQ j| ≤ D) :
    |E.bidMap (logit κ) u p k - E'.bidMap (logit κ) u p' k| ≤ R * (κ * w) + D := by
  choose c hc hcv using fun x => logit_factor hκ (hv x)
  have hne := E'.prod_nonempty k
  have hpos : ∀ z ∈ (univ : Finset X) ×ˢ E'.accept k, 0 < E'.weight (logit κ) u p' z := fun z _ =>
    E'.weight_pos (logit_pos κ) u p' z
  have h1 : E.bidMap (logit κ) u p k = avg (univ ×ˢ E'.accept k) (fun z => E'.weight (logit κ) u p' z
      * Real.exp (κ * (E.val u p z.1 z.2 - E'.val u p' z.1 z.2) + c z.1)) (fun z => E.δ * E.EQ z.2) := by
    unfold Economy.bidMap
    rw [hacc]
    congr 1
    funext z
    unfold Economy.weight
    rw [hcv, hμ]; ring
  have h2 := avg_lip hne (E'.weight (logit κ) u p') (fun z => E.δ * E.EQ z.2)
    (fun z => κ * (E.val u p z.1 z.2 - E'.val u p' z.1 z.2) + c z.1) hpos (D := R) (W := 4 * (κ * w))
    (fun i _ j _ => hR _ _) (fun i _ j _ => by
      have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (hv i.1 i.2)).2 hκ
      have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (hv j.1 j.2)).1 hκ
      have a3 := (abs_le.1 (hc i.1)).2
      have a4 := (abs_le.1 (hc j.1)).1
      linarith)
  rw [← h1] at h2
  have h3 := avg_diff hne (E'.weight (logit κ) u p') (fun z => E.δ * E.EQ z.2)
    (fun z => E'.δ * E'.EQ z.2) hpos (fun z _ => hD z.2)
  have h4 : avg (univ ×ˢ E'.accept k) (E'.weight (logit κ) u p') (fun z => E'.δ * E'.EQ z.2)
    = E'.bidMap (logit κ) u p' k := rfl
  rw [h4] at h3
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ R * (4 * (κ * w)) / 4 + D := add_le_add h2 h3
    _ = _ := by ring

/-! ### Values and repayment with a random cost of default -/

section values

variable {ζ : Measure ℝ} [IsProbabilityMeasure ζ] {ℓ : ℝ}

/-- Value before the default decision when default yields `VD + t` and `t` has law `ζ`. -/
noncomputable def wv (ζ : Measure ℝ) (VR : S → ι → ℝ) (VD : S → ℝ) (s : S) (b : ι) : ℝ :=
  ∫ t, max (VR s b) (VD s + t) ∂ζ

/-- Probability of repayment. -/
noncomputable def rp (ζ : Measure ℝ) (VR : S → ι → ℝ) (VD : S → ℝ) (s : S) (b : ι) : ℝ :=
  ζ.real {t | VD s + t ≤ VR s b}

omit [Fintype ι] [LinearOrder ι] [Fintype S] in
lemma wv_close (hζ : Integrable (fun t : ℝ => t) ζ) {VR VR' : S → ι → ℝ} {VD VD' : S → ℝ} {D : ℝ}
    (h1 : ∀ s b, |VR s b - VR' s b| ≤ D) (h2 : ∀ s, |VD s - VD' s| ≤ D) (s : S) (b : ι) :
    |wv ζ VR VD s b - wv ζ VR' VD' s b| ≤ D := by
  have hi : ∀ a c : ℝ, Integrable (fun t => max a (c + t)) ζ := fun a c =>
    (integrable_const a).sup ((integrable_const c).add hζ)
  have key : ∀ a c a' c' : ℝ, a ≤ a' + D → c ≤ c' + D →
      ∫ t, max a (c + t) ∂ζ ≤ ∫ t, max a' (c' + t) ∂ζ + D := fun a c a' c' ha hc => by
    have e : ∫ t, max a' (c' + t) ∂ζ + D = ∫ t, (max a' (c' + t) + D) ∂ζ := by
      rw [integral_add (hi a' c') (integrable_const _)]; simp
    rw [e]
    refine integral_mono (hi a c) ((hi a' c').add (integrable_const _)) fun t => ?_
    refine max_le (ha.trans ?_) ?_
    · have := le_max_left a' (c' + t); linarith
    · have := le_max_right a' (c' + t); linarith
  have a1 := abs_le.1 (h1 s b)
  have a2 := abs_le.1 (h2 s)
  unfold wv
  rw [abs_le]
  constructor
  · linarith [key (VR' s b) (VD' s) (VR s b) (VD s) (by linarith) (by linarith)]
  · linarith [key (VR s b) (VD s) (VR' s b) (VD' s) (by linarith) (by linarith)]

lemma cdf_close (hℓ : ∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a)) (a b : ℝ) :
    |ζ.real (Set.Iic a) - ζ.real (Set.Iic b)| ≤ ℓ * |a - b| := by
  have key : ∀ a b : ℝ, a ≤ b → |ζ.real (Set.Iic a) - ζ.real (Set.Iic b)| ≤ ℓ * |a - b| := fun a b hab => by
    have h1 : ζ.real (Set.Iic b) = ζ.real (Set.Iic a) + ζ.real (Set.Ioc a b) := by
      rw [← Set.Iic_union_Ioc_eq_Iic hab]
      exact measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    have h2 := hℓ a b hab
    have h3 : 0 ≤ ζ.real (Set.Ioc a b) := measureReal_nonneg
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab), h1, abs_le]
    constructor <;> linarith
  rcases le_total a b with h | h
  · exact key a b h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a h

omit [Fintype ι] [LinearOrder ι] [Fintype S] [IsProbabilityMeasure ζ] in
lemma rp_eq (VR : S → ι → ℝ) (VD : S → ℝ) (s : S) (b : ι) :
    rp ζ VR VD s b = ζ.real (Set.Iic (VR s b - VD s)) := by
  unfold rp; congr 1; ext t; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
  constructor <;> intro h <;> linarith

omit [Fintype ι] [LinearOrder ι] [Fintype S] in
lemma rp_mem (VR : S → ι → ℝ) (VD : S → ℝ) (s : S) (b : ι) : 0 ≤ rp ζ VR VD s b ∧ rp ζ VR VD s b ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

omit [Fintype ι] [LinearOrder ι] [Fintype S] in
lemma rp_close (hℓ0 : 0 ≤ ℓ) (hℓ : ∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a))
    {VR VR' : S → ι → ℝ} {VD VD' : S → ℝ} {D : ℝ} (h1 : ∀ s b, |VR s b - VR' s b| ≤ D)
    (h2 : ∀ s, |VD s - VD' s| ≤ D) (s : S) (b : ι) :
    |rp ζ VR VD s b - rp ζ VR' VD' s b| ≤ ℓ * (2 * D) := by
  rw [rp_eq, rp_eq]
  refine (cdf_close hℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ hℓ0)
  have a1 := abs_le.1 (h1 s b)
  have a2 := abs_le.1 (h2 s)
  rw [abs_le]; constructor <;> linarith

omit [Fintype ι] [LinearOrder ι] [Fintype S] in
lemma rp_spread (hℓ0 : 0 ≤ ℓ) (hℓ : ∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a))
    {VR : S → ι → ℝ} {VD : S → ℝ} {D : ℝ} (s : S) {i j : ι} (h : |VR s i - VR s j| ≤ D) :
    |rp ζ VR VD s i - rp ζ VR VD s j| ≤ ℓ * D := by
  rw [rp_eq, rp_eq]
  refine (cdf_close hℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ hℓ0)
  rwa [sub_sub_sub_cancel_right]

end values

/-- A weighted mean of numbers of size at most `D` has size at most `D`. -/
lemma mean_abs {α : Type*} [Fintype α] {w f : α → ℝ} {D : ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hf : ∀ i, |f i| ≤ D) : |∑ i, w i * f i| ≤ D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |w i * f i| ≤ ∑ i, w i * D := sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (h0 i)]; exact mul_le_mul_of_nonneg_left (hf i) (h0 i)
    _ = D := by rw [← sum_mul, h1, one_mul]

end OR02
