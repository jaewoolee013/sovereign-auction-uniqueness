import OR01Softmax

/-!
# O-R01, the triangular structure of the pay-as-bid auction

`before i` are the increments that are executed whenever `i` is, except `i` itself. The weights
`wt a i = ∏ (1 + a |inc k|)` over `k ∈ before i` turn the estimate of `OR01Main` into a strict
decrease (`weighted_decrease`).
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

namespace Economy

variable (E : Economy ι X S)

lemma mem_accept {j k : ι} :
    j ∈ E.accept k ↔ (E.resid ≤ E.debt k ∧ k ≤ j) ∨ (E.debt k < E.resid ∧ j ≤ k) := by
  unfold accept
  split_ifs with h
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

lemma self_mem_accept (k : ι) : k ∈ E.accept k := by
  rw [mem_accept]
  rcases le_or_gt E.resid (E.debt k) with h | h
  · exact Or.inl ⟨h, le_rfl⟩
  · exact Or.inr ⟨h, le_rfl⟩

lemma accept_nonempty (k : ι) : (E.accept k).Nonempty := ⟨k, E.self_mem_accept k⟩

/-- Two final choices at which `k` is executed can only differ in increments beyond `k`. -/
lemma beyond {j j' k i : ι} (hj : j ∈ E.accept k) (hj' : j' ∈ E.accept k)
    (h1 : j ∈ E.accept i) (h2 : j' ∉ E.accept i) : i ∈ E.accept k ∧ i ≠ k := by
  have hne : i ≠ k := by rintro rfl; exact h2 hj'
  refine ⟨?_, hne⟩
  rw [mem_accept] at *
  push Not at h2
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have h3 := h2.1 a1
    rcases hj' with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact Or.inl ⟨c1, (c2.trans_lt h3).le⟩
    · rcases hj with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact absurd d1 (not_le.2 c1)
      · exact Or.inr ⟨c1, a2.trans d2⟩
  · have h3 := h2.2 a1
    rcases hj' with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rcases hj with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact Or.inl ⟨c1, d2.trans a2⟩
      · exact absurd c1 (not_le.2 d1)
    · exact Or.inr ⟨c1, (h3.trans_le c2).le⟩

/-- Increments that are executed whenever `i` is, except `i`. -/
noncomputable def before (i : ι) : Finset ι := univ.filter (fun k => i ∈ E.accept k ∧ k ≠ i)

lemma before_issue {i : ι} (h : E.resid ≤ E.debt i) :
    E.before i = univ.filter (fun k => E.resid ≤ E.debt k ∧ k < i) := by
  ext k
  simp only [before, mem_filter, mem_univ, true_and, mem_accept]
  constructor
  · rintro ⟨⟨a, b⟩ | ⟨a, b⟩, c⟩
    · exact ⟨a, lt_of_le_of_ne b c⟩
    · exact absurd (h.trans (E.debt_mono.monotone b)) (not_le.2 a)
  · rintro ⟨a, b⟩
    exact ⟨Or.inl ⟨a, b.le⟩, b.ne⟩

lemma before_buyback {i : ι} (h : E.debt i < E.resid) :
    E.before i = univ.filter (fun k => E.debt k < E.resid ∧ i < k) := by
  ext k
  simp only [before, mem_filter, mem_univ, true_and, mem_accept]
  constructor
  · rintro ⟨⟨a, b⟩ | ⟨a, b⟩, c⟩
    · exact absurd (a.trans (E.debt_mono.monotone b)) (not_le.2 h)
    · exact ⟨a, lt_of_le_of_ne b (Ne.symm c)⟩
  · rintro ⟨a, b⟩
    exact ⟨Or.inr ⟨a, b.le⟩, b.ne'⟩

/-- Total size of the auction: the sum of all increments, `b_N - b_1` when the residual debt lies
between the smallest and the largest grid point. -/
noncomputable def size : ℝ := ∑ k, |E.inc k|

lemma size_nonneg : 0 ≤ E.size := sum_nonneg fun _ _ => abs_nonneg _

noncomputable def wt (a : ℝ) (i : ι) : ℝ := ∏ k ∈ E.before i, (1 + a * |E.inc k|)

lemma one_le_wt {a : ℝ} (ha : 0 ≤ a) (i : ι) : 1 ≤ E.wt a i :=
  one_le_prod₀ fun k _ => by have := mul_nonneg ha (abs_nonneg (E.inc k)); linarith

lemma wt_le {a : ℝ} (ha : 0 ≤ a) (i : ι) : E.wt a i ≤ Real.exp (a * E.size) := by
  unfold wt size
  rw [mul_sum, Real.exp_sum]
  have h0 : ∀ k, 0 ≤ 1 + a * |E.inc k| := fun k => by
    have := mul_nonneg ha (abs_nonneg (E.inc k)); linarith
  refine (prod_le_prod₀ (g := fun k => Real.exp (a * |E.inc k|)) (fun k _ => h0 k)
    fun k _ => by linarith [Real.add_one_le_exp (a * |E.inc k|)]).trans ?_
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun k _ => (Real.exp_pos _).le)
    fun k _ _ => Real.one_le_exp (mul_nonneg ha (abs_nonneg _))

/-- Telescoping of the weights along one side of the auction. -/
lemma wt_telescope (a : ℝ) (i : ι) :
    E.wt a i = 1 + ∑ k ∈ E.before i, a * |E.inc k| * E.wt a k := by
  unfold wt
  rcases le_or_gt E.resid (E.debt i) with h | h
  · rw [prod_one_add_ordered]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    congr 1
    rw [E.before_issue h] at hk ⊢
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [E.before_issue hk.1]
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hk.2⟩, h.2⟩⟩
  · rw [prod_one_add_ordered']
    congr 1
    refine sum_congr rfl fun k hk => ?_
    congr 1
    rw [E.before_buyback h] at hk ⊢
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [E.before_buyback hk.1]
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hk.2.trans h.2⟩, h.2⟩⟩

/-- Increments whose bid is executed at two or more final debt levels. The bids for the others (the
largest issuance and the largest buyback) are pinned down by the value of debt alone. -/
noncomputable def inner : Finset ι := univ.filter (fun k => ∃ j ∈ E.accept k, j ≠ k)

lemma accept_of_not_inner {k : ι} (h : k ∉ E.inner) : E.accept k = {k} := by
  simp only [inner, mem_filter, mem_univ, true_and, not_exists, not_and, not_not] at h
  exact eq_singleton_iff_unique_mem.2 ⟨E.self_mem_accept k, h⟩

lemma before_subset_inner (i : ι) : E.before i ⊆ E.inner := by
  intro k hk
  simp only [before, inner, mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨i, hk.1, hk.2.symm⟩

/-- Total weighted size of the inner increments. -/
noncomputable def mass (a : ℝ) : ℝ := ∑ k ∈ E.inner, |E.inc k| * E.wt a k

lemma mass_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ E.mass a :=
  sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (E.one_le_wt ha k))

lemma mass_zero_le : E.mass 0 ≤ E.size := by
  unfold mass size
  simp only [wt, zero_mul, add_zero, prod_const_one, mul_one]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

lemma mass_le {a : ℝ} (ha : 0 ≤ a) : E.mass a ≤ E.size * Real.exp (a * E.size) := by
  unfold mass size
  rw [sum_mul]
  exact (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (E.wt_le ha k) (abs_nonneg _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- The weights telescope on each side of the auction. -/
lemma mul_mass_le_prod {a : ℝ} (ha : 0 ≤ a) :
    a * E.mass a ≤ ∏ k ∈ E.inner, (1 + a * |E.inc k|) - 1 := by
  set f : ι → ℝ := fun k => a * |E.inc k| with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => mul_nonneg ha (abs_nonneg _)
  set I : Finset ι := E.inner.filter (fun k => E.resid ≤ E.debt k) with hI
  set B : Finset ι := E.inner.filter (fun k => ¬ E.resid ≤ E.debt k) with hB
  have hwI : ∀ k ∈ I, E.wt a k = ∏ j ∈ I.filter (fun j => j < k), (1 + f j) := fun k hk => by
    unfold wt
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    constructor
    · intro hj
      have h1 := E.before_subset_inner k hj
      rw [E.before_issue (mem_filter.1 hk).2] at hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_filter.2 ⟨mem_filter.2 ⟨h1, hj.1⟩, hj.2⟩
    · intro hj
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      rw [E.before_issue (mem_filter.1 hk).2]
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2, h2⟩
  have hwB : ∀ k ∈ B, E.wt a k = ∏ j ∈ B.filter (fun j => k < j), (1 + f j) := fun k hk => by
    unfold wt
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    constructor
    · intro hj
      have h1 := E.before_subset_inner k hj
      rw [E.before_buyback (not_le.1 (mem_filter.1 hk).2)] at hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_filter.2 ⟨mem_filter.2 ⟨h1, not_le.2 hj.1⟩, hj.2⟩
    · intro hj
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      rw [E.before_buyback (not_le.1 (mem_filter.1 hk).2)]
      exact mem_filter.2 ⟨mem_univ _, not_le.1 (mem_filter.1 h1).2, h2⟩
  have hsplit : a * E.mass a = ∑ k ∈ I, f k * E.wt a k + ∑ k ∈ B, f k * E.wt a k := by
    rw [hI, hB, sum_filter_add_sum_filter_not]
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by simp only [hf]; ring
  have h1 : 1 + ∑ k ∈ I, f k * E.wt a k = ∏ k ∈ I, (1 + f k) := by
    rw [prod_one_add_ordered]
    congr 1
    exact sum_congr rfl fun k hk => by rw [hwI k hk]
  have h2 : 1 + ∑ k ∈ B, f k * E.wt a k = ∏ k ∈ B, (1 + f k) := by
    rw [prod_one_add_ordered']
    congr 1
    exact sum_congr rfl fun k hk => by rw [hwB k hk]
  have h3 : (∏ k ∈ I, (1 + f k)) * ∏ k ∈ B, (1 + f k) = ∏ k ∈ E.inner, (1 + f k) := by
    rw [hI, hB, prod_filter_mul_prod_filter_not]
  have h4 : 1 ≤ ∏ k ∈ I, (1 + f k) := one_le_prod₀ fun k _ => by linarith [hf0 k]
  have h5 : 1 ≤ ∏ k ∈ B, (1 + f k) := one_le_prod₀ fun k _ => by linarith [hf0 k]
  rw [← h3]
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)]

lemma prod_inner_le {a : ℝ} (ha : 0 ≤ a) :
    ∏ k ∈ E.inner, (1 + a * |E.inc k|) ≤ Real.exp (a * E.size) := by
  unfold size
  rw [mul_sum, Real.exp_sum]
  have h0 : ∀ k, 0 ≤ a * |E.inc k| := fun k => mul_nonneg ha (abs_nonneg _)
  refine (prod_le_prod₀ (g := fun k => Real.exp (a * |E.inc k|)) (fun k _ => by linarith [h0 k])
    fun k _ => by linarith [Real.add_one_le_exp (a * |E.inc k|)]).trans ?_
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun k _ => (Real.exp_pos _).le)
    fun k _ _ => Real.one_le_exp (h0 k)

lemma mul_mass_le {a : ℝ} (ha : 0 ≤ a) : a * E.mass a ≤ Real.exp (a * E.size) - 1 := by
  linarith [E.mul_mass_le_prod ha, E.prod_inner_le ha]

/-- Sum of `e` over the increments beyond `k`. -/
noncomputable def beyondSum (e : ι → ℝ) (k : ι) : ℝ :=
  ∑ i ∈ (E.accept k).filter (fun i => i ≠ k), e i

lemma weighted_decrease {a c : ℝ} (ha : 0 ≤ a) (e e' : ι → ℝ) (he : ∀ k, 0 ≤ e k)
    (hz : ∀ k, k ∉ E.inner → e' k = 0)
    (hb : ∀ k, e' k ≤ |E.inc k| * (a * E.beyondSum e k + c * ∑ i, e i)) :
    ∑ k, E.wt a k * e' k + (1 - c * E.mass a) * ∑ i, e i
      ≤ ∑ k, E.wt a k * e k := by
  have hw : ∀ k, 0 ≤ E.wt a k := fun k => zero_le_one.trans (E.one_le_wt ha k)
  have h1 : ∑ k, E.wt a k * e' k
      ≤ ∑ k ∈ E.inner, E.wt a k * (|E.inc k| * (a * E.beyondSum e k + c * ∑ i, e i)) := by
    rw [← sum_subset (subset_univ E.inner) fun k _ hk => by rw [hz k hk, mul_zero]]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (hw k)
  have h2 : ∑ k ∈ E.inner, E.wt a k * (|E.inc k| * (a * E.beyondSum e k + c * ∑ i, e i))
      = ∑ k ∈ E.inner, a * |E.inc k| * E.wt a k * E.beyondSum e k
        + c * (∑ i, e i) * ∑ k ∈ E.inner, |E.inc k| * E.wt a k := by
    rw [mul_sum (s := E.inner) (f := fun k => |E.inc k| * E.wt a k), ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h2' : ∑ k ∈ E.inner, a * |E.inc k| * E.wt a k * E.beyondSum e k
      ≤ ∑ k, a * |E.inc k| * E.wt a k * E.beyondSum e k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mul_nonneg
      (mul_nonneg (mul_nonneg ha (abs_nonneg _)) (hw k)) (sum_nonneg fun i _ => he i)
  have h3 : ∑ k, a * |E.inc k| * E.wt a k * E.beyondSum e k = ∑ i, (E.wt a i - 1) * e i := by
    unfold beyondSum
    simp_rw [mul_sum, sum_filter]
    have : ∀ k, ∑ i ∈ E.accept k, (if i ≠ k then a * |E.inc k| * E.wt a k * e i else 0)
        = ∑ i, if i ∈ E.accept k ∧ k ≠ i then a * |E.inc k| * E.wt a k * e i else 0 := by
      intro k
      rw [← sum_filter, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; simp [ne_comm]
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    have := E.wt_telescope a i
    rw [eq_comm, sub_mul, one_mul]
    nth_rewrite 1 [this]
    rw [add_mul, one_mul, add_sub_cancel_left, sum_mul]
    rfl
  have h6 : ∑ i, (E.wt a i - 1) * e i = ∑ i, E.wt a i * e i - ∑ i, e i := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [h3, h6] at h2'
  unfold mass
  linarith

/-- Change of revenue between two bid schedules. -/
lemma revenue_sub (p p' : ι → ℝ) (j : ι) :
    E.revenue p' j - E.revenue p j
      = ∑ k, if j ∈ E.accept k then (p' k - p k) * E.inc k else 0 := by
  unfold revenue
  rw [← sum_sub_distrib, ← sum_filter]
  exact sum_congr rfl fun k _ => by ring

lemma revenue_diff_bound (p p' : ι → ℝ) (j j' : ι) :
    (E.revenue p' j - E.revenue p j) - (E.revenue p' j' - E.revenue p j')
      ≤ ∑ k, if (j ∈ E.accept k ↔ j' ∈ E.accept k) then 0 else |E.inc k| * |p' k - p k| := by
  rw [revenue_sub, revenue_sub, ← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  have h := abs_mul (p' k - p k) (E.inc k)
  have h1 := le_abs_self ((p' k - p k) * E.inc k)
  have h2 := neg_abs_le ((p' k - p k) * E.inc k)
  by_cases a : j ∈ E.accept k <;> by_cases b : j' ∈ E.accept k <;> simp [a, b] <;> nlinarith

lemma revenue_diff_le (p p' : ι → ℝ) (j j' : ι) :
    (E.revenue p' j - E.revenue p j) - (E.revenue p' j' - E.revenue p j')
      ≤ ∑ k, |E.inc k| * |p' k - p k| := by
  refine (E.revenue_diff_bound p p' j j').trans (sum_le_sum fun k _ => ?_)
  split_ifs
  · positivity
  · exact le_rfl

lemma revenue_diff_le_beyond (p p' : ι → ℝ) {j j' k : ι} (hj : j ∈ E.accept k)
    (hj' : j' ∈ E.accept k) :
    (E.revenue p' j - E.revenue p j) - (E.revenue p' j' - E.revenue p j')
      ≤ E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k := by
  refine (E.revenue_diff_bound p p' j j').trans ?_
  unfold beyondSum
  have : ∀ i, (if (j ∈ E.accept i ↔ j' ∈ E.accept i) then 0 else |E.inc i| * |p' i - p i|)
      ≤ if i ∈ (E.accept k).filter (fun i => i ≠ k) then |E.inc i| * |p' i - p i| else 0 := by
    intro i
    by_cases h : (j ∈ E.accept i ↔ j' ∈ E.accept i)
    · rw [ite_eq_left h]; split_ifs
      · positivity
      · exact le_rfl
    · rw [ite_eq_right h, ite_eq_left]
      rw [mem_filter]
      by_cases h1 : j ∈ E.accept i
      · exact E.beyond hj hj' h1 fun h2 => h ⟨fun _ => h2, fun _ => h1⟩
      · have h2 : j' ∈ E.accept i := by
          by_contra h2; exact h ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        exact E.beyond hj' hj h2 h1
  refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; simp

lemma abs_revenue_sub_le (p p' : ι → ℝ) (j : ι) :
    |E.revenue p' j - E.revenue p j| ≤ ∑ k, |E.inc k| * |p' k - p k| := by
  rw [revenue_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  split_ifs
  · rw [abs_mul, mul_comm]
  · rw [abs_zero]; positivity

end Economy

end OR01
