import OR02Book

/-!
# O-R02, increments of the grid as lots

Two combinatorial facts about one side of the auction: revenue is the sum of the increments at their
own prices, and lots placed on the increments in descending price order reproduce those prices.
-/

open Finset

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

lemma accept_eq_before (E : Economy ι X S) (j : ι) :
    univ.filter (fun k => j ∈ E.accept k) = insert j (E.before j) := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_insert, Economy.before]
  constructor
  · intro h
    by_cases hk : k = j
    · exact Or.inl hk
    · exact Or.inr ⟨h, hk⟩
  · rintro (rfl | h)
    · exact E.self_mem_accept _
    · exact h.1

lemma not_mem_before (E : Economy ι X S) (j : ι) : j ∉ E.before j := by simp [Economy.before]

/-- The increments before `j` are none, or those of a previous grid point on the same side. -/
lemma before_cases (E : Economy ι X S) (j : ι) : E.before j = ∅ ∨
    ∃ i ∈ E.before j, (E.resid ≤ E.debt i ↔ E.resid ≤ E.debt j) ∧
      E.before j = insert i (E.before i) := by
  rcases (E.before j).eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  right
  rcases le_or_gt E.resid (E.debt j) with hj | hj
  · obtain ⟨i, hi, hmax⟩ := (E.before j).exists_max_image id hne
    have hi' := hi
    rw [E.before_issue hj] at hi' hmax
    simp only [mem_filter, mem_univ, true_and, id] at hi' hmax
    refine ⟨i, hi, by simp [hj, hi'.1], ?_⟩
    rw [E.before_issue hj, E.before_issue hi'.1]
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases (hmax k h).eq_or_lt with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h.1, h'⟩
    · rintro (rfl | h)
      · exact hi'
      · exact ⟨h.1, h.2.trans hi'.2⟩
  · obtain ⟨i, hi, hmin⟩ := (E.before j).exists_min_image id hne
    have hi' := hi
    rw [E.before_buyback hj] at hi' hmin
    simp only [mem_filter, mem_univ, true_and, id] at hi' hmin
    refine ⟨i, hi, by simp [not_le.2 hj, not_le.2 hi'.1], ?_⟩
    rw [E.before_buyback hj, E.before_buyback hi'.1]
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases (hmin k h).eq_or_lt with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨h.1, h'⟩
    · rintro (rfl | h)
      · exact hi'
      · exact ⟨h.1, hi'.2.trans h.2⟩

/-- Units that change hands when the final debt is `b_j`. -/
noncomputable def units (E : Economy ι X S) (j : ι) : ℝ := |E.debt j - E.resid|

lemma same_side {E : Economy ι X S} {j k : ι} (hk : k ∈ E.before j) :
    E.resid ≤ E.debt k ↔ E.resid ≤ E.debt j := by
  rcases le_or_gt E.resid (E.debt j) with hj | hj
  · rw [E.before_issue hj] at hk
    simp only [mem_filter, mem_univ, true_and] at hk
    simp [hj, hk.1]
  · rw [E.before_buyback hj] at hk
    simp only [mem_filter, mem_univ, true_and] at hk
    simp [not_le.2 hj, not_le.2 hk.1]

lemma abs_inc_issue (E : Economy ι X S) {k : ι} (h : E.resid ≤ E.debt k) : |E.inc k| = E.inc k :=
  abs_of_nonneg (E.inc_nonneg h)

lemma abs_inc_buyback (E : Economy ι X S) {k : ι} (h : E.debt k < E.resid) : |E.inc k| = -E.inc k :=
  abs_of_neg (E.inc_neg h)

lemma units_eq (E : Economy ι X S) (j : ι) : units E j = ∑ k ∈ insert j (E.before j), |E.inc k| := by
  have hq := E.market_clears j
  unfold Economy.quantity at hq
  rw [accept_eq_before] at hq
  have hr : (1 - E.lam) * E.b0 = E.resid := rfl
  rw [hr] at hq
  unfold units
  rcases le_or_gt E.resid (E.debt j) with hj | hj
  · rw [abs_of_nonneg (sub_nonneg.2 hj), ← hq]
    refine sum_congr rfl fun k hk => (abs_inc_issue E ?_).symm
    rcases mem_insert.1 hk with rfl | hk
    · exact hj
    · exact (same_side hk).2 hj
  · rw [abs_of_neg (sub_neg.2 hj), ← hq, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => (abs_inc_buyback E ?_).symm
    rcases mem_insert.1 hk with rfl | hk
    · exact hj
    · exact not_le.1 fun h => absurd ((same_side hk).1 h) (not_le.2 hj)

lemma units_split (E : Economy ι X S) (j : ι) :
    units E j = |E.inc j| + ∑ k ∈ E.before j, |E.inc k| := by
  rw [units_eq, sum_insert (not_mem_before E j)]

/-- If a book prices every unit of increment `k` at `P k`, for `k` on the side of `side`, then the
revenue from the units up to `b_j` is the sum of the executed increments at their own prices. -/
lemma pays_chain (E : Economy ι X S) (B : Book L) (P : ι → ℝ) (side : Prop)
    (hprice : ∀ k, (E.resid ≤ E.debt k ↔ side) → ∀ i, units E k - |E.inc k| < i → i ≤ units E k →
      B.IsPriceAt i (P k)) (j : ι) (hj : E.resid ≤ E.debt j ↔ side) {f : L → ℝ} {c : ℝ}
    (hf : B.Priority (units E j) f c) :
    B.pays f = ∑ k ∈ insert j (E.before j), P k * |E.inc k| := by
  classical
  induction h : (E.before j).card using Nat.strong_induction_on generalizing j f c with
  | _ n ih =>
  have hT : units E j ≤ B.total := by
    rw [← hf.sum_eq]; exact sum_le_sum fun l _ => hf.le_size l
  have h0 : 0 ≤ units E j := abs_nonneg _
  rcases before_cases E j with hb | ⟨i, hi, hside, hb⟩
  · obtain ⟨f0, c0, h1⟩ := B.exists_clears le_rfl (h0.trans hT)
    have hz : ∀ l, f0 l = 0 := fun l =>
      (sum_eq_zero_iff_of_nonneg fun k _ => h1.nonneg k).1 h1.sum_eq l (mem_univ l)
    have hp0 : B.pays f0 = 0 := by unfold Book.pays; simp [hz]
    have hu : units E j = |E.inc j| := by rw [units_split, hb, sum_empty, add_zero]
    have := Book.pays_step hf h1.toPriority h0 fun i h2 h3 =>
      hprice j hj i (by rw [hu, sub_self]; exact h2) h3
    rw [hp0, sub_zero, sub_zero] at this
    rw [this, hb, insert_empty_eq, sum_singleton, hu]
  · have hu : units E j = |E.inc j| + units E i := by rw [units_split, hb, units_eq E i]
    have hle : units E i ≤ units E j := by rw [hu]; linarith [abs_nonneg (E.inc j)]
    obtain ⟨f1, c1, h1⟩ := B.exists_clears (abs_nonneg _ : 0 ≤ units E i) (hle.trans hT)
    have hstep := Book.pays_step hf h1.toPriority hle fun t h2 h3 =>
      hprice j hj t (by rw [hu]; have : units E i < t := h2; linarith) h3
    have hcard : (E.before i).card < n := by
      rw [← h, hb, card_insert_of_notMem (not_mem_before E i)]; omega
    have hrec := ih _ hcard i (hside.trans hj) h1.toPriority rfl
    rw [sum_insert (not_mem_before E j), hb, ← hrec]
    have : units E j - |E.debt i - E.resid| = |E.inc j| := by
      have : |E.debt i - E.resid| = units E i := rfl
      rw [this, hu]; ring
    rw [this] at hstep
    linarith

/-- Lots on the increments of one side, offered in the order of the grid, give every unit of
increment `k` the price of lot `k`. -/
lemma priceAt_chain (E : Economy ι X S) (B : Book ι) (side : Prop)
    (hsize : ∀ k, (E.resid ≤ E.debt k ↔ side) → B.size k = |E.inc k|)
    (_hoff : ∀ k, ¬ (E.resid ≤ E.debt k ↔ side) → B.size k = 0)
    (hfirst : ∀ k l, (E.resid ≤ E.debt k ↔ side) → B.size k ≠ 0 → l ∈ E.before k → B.size l ≠ 0 →
      B.price k ≤ B.price l)
    (hafter : ∀ k l, (E.resid ≤ E.debt k ↔ side) → B.size k ≠ 0 → B.size l ≠ 0 →
      B.price k < B.price l → l ∈ E.before k)
    (k : ι) (hk : E.resid ≤ E.debt k ↔ side) (i : ℝ) (h1 : units E k - |E.inc k| < i)
    (h2 : i ≤ units E k) : B.IsPriceAt i (B.price k) := by
  classical
  have hk0 : B.size k ≠ 0 := fun h => by
    rw [hsize k hk] at h; rw [h] at h1; linarith
  have hbef : ∑ l ∈ E.before k, B.size l = units E k - |E.inc k| := by
    rw [units_split, add_sub_cancel_left]
    exact sum_congr rfl fun l hl => hsize l ((same_side hl).trans hk)
  constructor
  · refine lt_of_le_of_lt ?_ h1
    rw [← hbef]
    unfold Book.above
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => B.size_nonneg l
    simp only [mem_filter, mem_univ, true_and] at hl
    exact hafter k l hk hk0 hl.2 hl.1
  · refine h2.trans ?_
    rw [units_split, add_comm]
    have : ∑ l ∈ E.before k, |E.inc l| = ∑ l ∈ E.before k, B.size l :=
      sum_congr rfl fun l hl => (hsize l ((same_side hl).trans hk)).symm
    rw [this, ← hsize k hk, add_comm, ← sum_insert (f := B.size) (not_mem_before E k)]
    unfold Book.atLeast
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => B.size_nonneg l
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hl ⊢
    rcases hl.1 with rfl | hl'
    · exact le_rfl
    · exact hfirst k l hk hk0 hl' hl.2

end OR02
