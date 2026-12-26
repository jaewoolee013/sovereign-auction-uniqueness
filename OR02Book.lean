import OR01Arum

/-!
# O-R02, the bid book of a discriminatory price auction

Investors submit finitely many lots `(price, size)`. To raise `t` units the government accepts lots
from the highest price down; only lots at the lowest accepted price (the marginal price) can be
filled in part. Accepted lots pay their own price. Nothing here refers to the debt grid.
-/

open Finset

namespace OR02

/-- Finitely many lots, each with a limit price and a size. -/
structure Book (L : Type*) where
  price : L → ℝ
  size : L → ℝ
  size_nonneg : ∀ l, 0 ≤ size l

namespace Book

variable {L : Type*} [Fintype L] (B : Book L)

noncomputable def total : ℝ := ∑ l, B.size l

/-- Quantity bid at prices of at least `c`. -/
noncomputable def atLeast (c : ℝ) : ℝ := ∑ l ∈ univ.filter (fun l => c ≤ B.price l), B.size l

/-- Quantity bid at prices above `c`. -/
noncomputable def above (c : ℝ) : ℝ := ∑ l ∈ univ.filter (fun l => c < B.price l), B.size l

/-- `c` is the height of the aggregate bid function at the `i`-th unit. -/
def IsPriceAt (i c : ℝ) : Prop := B.above c < i ∧ i ≤ B.atLeast c

/-- Price priority: `t` units are allocated, every lot above `c` is filled, no lot below `c` is. -/
structure Priority (t : ℝ) (f : L → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ f l
  le_size : ∀ l, f l ≤ B.size l
  sum_eq : ∑ l, f l = t
  full : ∀ l, c < B.price l → f l = B.size l
  none : ∀ l, B.price l < c → f l = 0

/-- The auction clears: price priority, and `c` is the lowest accepted price. -/
structure Clears (t : ℝ) (f : L → ℝ) (c : ℝ) : Prop extends B.Priority t f c where
  marginal : 0 < t → ∃ l, B.price l = c ∧ 0 < f l

/-- What accepted lots pay in total. -/
noncomputable def pays (f : L → ℝ) : ℝ := ∑ l, B.price l * f l

variable {B}

lemma above_nonneg (c : ℝ) : 0 ≤ B.above c := sum_nonneg fun l _ => B.size_nonneg l

lemma above_le_atLeast (c : ℝ) : B.above c ≤ B.atLeast c :=
  sum_le_sum_of_subset_of_nonneg (fun l => by simp only [mem_filter, mem_univ, true_and]; exact le_of_lt)
    fun l _ _ => B.size_nonneg l

lemma atLeast_le_above {c c' : ℝ} (h : c < c') : B.atLeast c' ≤ B.above c :=
  sum_le_sum_of_subset_of_nonneg
    (fun l => by simp only [mem_filter, mem_univ, true_and]; exact h.trans_le) fun l _ _ => B.size_nonneg l

lemma atLeast_le_total (c : ℝ) : B.atLeast c ≤ B.total :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => B.size_nonneg l

/-- The aggregate bid function is a function. -/
lemma IsPriceAt.unique {i c c' : ℝ} (h : B.IsPriceAt i c) (h' : B.IsPriceAt i c') : c = c' := by
  rcases lt_trichotomy c c' with hl | he | hl
  · linarith [atLeast_le_above (B := B) hl, h.1, h'.2]
  · exact he
  · linarith [atLeast_le_above (B := B) hl, h'.1, h.2]

/-- The aggregate bid function does not increase. -/
lemma IsPriceAt.antitone {i i' c c' : ℝ} (h : B.IsPriceAt i c) (h' : B.IsPriceAt i' c')
    (hi : i ≤ i') : c' ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  linarith [atLeast_le_above (B := B) hlt, h.1, h'.2]

/-- Every unit up to the total quantity bid has a price. -/
lemma exists_priceAt {i : ℝ} (h0 : 0 < i) (h1 : i ≤ B.total) : ∃ c, B.IsPriceAt i c := by
  classical
  have hne : (univ : Finset L).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    unfold total at h1
    rw [h, sum_empty] at h1
    linarith
  set S : Finset L := univ.filter (fun l => i ≤ B.atLeast (B.price l)) with hS
  have hSne : S.Nonempty := by
    obtain ⟨m, _, hm⟩ := exists_min_image univ B.price hne
    refine ⟨m, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have : B.atLeast (B.price m) = B.total := by
      unfold atLeast total
      rw [filter_true_of_mem fun l hl => hm l hl]
    rw [this]; exact h1
  obtain ⟨l, hl, hmax⟩ := exists_max_image S B.price hSne
  refine ⟨B.price l, ?_, (mem_filter.1 hl).2⟩
  by_contra hcon
  rw [not_lt] at hcon
  set A : Finset L := univ.filter (fun k => B.price l < B.price k) with hA
  have hAne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    unfold above at hcon
    rw [← hA, h, sum_empty] at hcon
    linarith
  obtain ⟨m, hm, hmin⟩ := exists_min_image A B.price hAne
  have hlm : B.price l < B.price m := (mem_filter.1 hm).2
  have : B.atLeast (B.price m) = B.above (B.price l) := by
    unfold atLeast above
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => hlm.trans_le h, fun h => hmin k (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  have hmS : m ∈ S := mem_filter.2 ⟨mem_univ _, by rw [this]; exact hcon⟩
  exact absurd (hmax m hmS) (not_le.2 hlm)

lemma sum_split (f : L → ℝ) (c : ℝ) : ∑ l, f l
    = ∑ l ∈ univ.filter (fun l => c < B.price l), f l
      + ∑ l ∈ univ.filter (fun l => ¬ c < B.price l), f l := by
  rw [sum_filter_add_sum_filter_not]

/-- Every quantity up to the total can be allocated. -/
lemma exists_clears {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ B.total) : ∃ f c, B.Clears t f c := by
  classical
  rcases h0.eq_or_lt with rfl | hpos
  · refine ⟨fun _ => 0, ∑ l, |B.price l|, ⟨⟨fun _ => le_rfl, B.size_nonneg, by simp, fun l hl => ?_,
      fun _ _ => rfl⟩, fun h => absurd h (lt_irrefl _)⟩⟩
    have : B.price l ≤ ∑ l, |B.price l| :=
      (le_abs_self _).trans (single_le_sum (f := fun l => |B.price l|) (fun _ _ => abs_nonneg _)
        (mem_univ l))
    linarith
  · obtain ⟨c, h2, h3⟩ := exists_priceAt hpos h1
    set e : ℝ := ∑ l ∈ univ.filter (fun l => B.price l = c), B.size l with he
    have hsplit : B.atLeast c = B.above c + e := by
      unfold atLeast above
      rw [he, ← sum_union]
      · congr 1
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_union]
        rw [le_iff_lt_or_eq, eq_comm (a := c)]
      · rw [disjoint_filter]
        intro l _ hl hl'
        linarith
    have hepos : 0 < e := by linarith
    set r : ℝ := (t - B.above c) / e with hr
    have hr0 : 0 < r := div_pos (by linarith) hepos
    have hr1 : r ≤ 1 := by rw [hr, div_le_one hepos]; linarith
    set f : L → ℝ := fun l => if c < B.price l then B.size l
      else if B.price l = c then r * B.size l else 0 with hf
    have hsum : ∑ l, f l = t := by
      have e1 : ∀ l, f l = (if c < B.price l then B.size l else 0)
          + (if B.price l = c then r * B.size l else 0) := fun l => by
        simp only [hf]
        by_cases hl : c < B.price l
        · simp [hl, hl.ne']
        · simp [hl]
      simp_rw [e1]
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum, ← he]
      have : r * e = t - B.above c := div_mul_cancel₀ _ hepos.ne'
      rw [this]
      unfold above
      ring
    refine ⟨f, c, ⟨⟨fun l => ?_, fun l => ?_, hsum, fun l hl => ?_, fun l hl => ?_⟩, fun _ => ?_⟩⟩
    · simp only [hf]
      split_ifs
      · exact B.size_nonneg l
      · exact mul_nonneg hr0.le (B.size_nonneg l)
      · exact le_rfl
    · simp only [hf]
      split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_left (B.size_nonneg l) hr1
      · exact B.size_nonneg l
    · simp only [hf]; rw [ite_eq_left hl]
    · simp only [hf]; rw [ite_eq_right (not_lt.2 hl.le), ite_eq_right hl.ne]
    · obtain ⟨l, hl, hlp⟩ : ∃ l ∈ univ.filter (fun l => B.price l = c), 0 < B.size l := by
        by_contra hcon
        push Not at hcon
        have := sum_nonpos hcon
        linarith
      have hlc := (mem_filter.1 hl).2
      refine ⟨l, hlc, ?_⟩
      simp only [hf]
      rw [ite_eq_right (by rw [hlc]; exact lt_irrefl _), ite_eq_left hlc]
      exact mul_pos hr0 hlp

/-- If `c` is a possible marginal price for `t`, every allocation of `t` with price priority fills
the lots above `c` and rejects the lots below `c`. -/
lemma Priority.at_price {t c c' : ℝ} {f : L → ℝ} (h : B.Priority t f c') (h1 : B.above c ≤ t)
    (h2 : t ≤ B.atLeast c) : B.Priority t f c := by
  classical
  refine ⟨h.nonneg, h.le_size, h.sum_eq, fun l hl => ?_, fun l hl => ?_⟩
  · rcases lt_or_ge c' (B.price l) with hc | hc
    · exact h.full l hc
    -- `c < price l ≤ c'`: only lots above `c` can be filled
    · have hz : ∀ k, ¬ c < B.price k → f k = 0 := fun k hk =>
        h.none k ((not_lt.1 hk).trans_lt (hl.trans_le hc))
      have e1 : ∑ k ∈ univ.filter (fun k => c < B.price k), f k = t := by
        rw [← h.sum_eq, sum_split (B := B) f c, sum_eq_zero (s := univ.filter fun l => ¬ c < B.price l)
          fun k hk => hz k (mem_filter.1 hk).2, add_zero]
      have e2 : ∑ k ∈ univ.filter (fun k => c < B.price k), (B.size k - f k) ≤ 0 := by
        rw [sum_sub_distrib, e1]; unfold above at h1; linarith
      have e3 := (sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (h.le_size k)).1
        (le_antisymm e2 (sum_nonneg fun k _ => sub_nonneg.2 (h.le_size k))) l
        (mem_filter.2 ⟨mem_univ _, hl⟩)
      linarith
  · rcases lt_or_ge (B.price l) c' with hc | hc
    · exact h.none l hc
    -- `c' ≤ price l < c`: all lots from `c` on are filled
    · have hz : ∀ k, c ≤ B.price k → f k = B.size k := fun k hk =>
        h.full k (hc.trans_lt (hl.trans_le hk))
      have e1 : ∑ k ∈ univ.filter (fun k => c ≤ B.price k), f k = B.atLeast c := by
        unfold atLeast; exact sum_congr rfl fun k hk => hz k (mem_filter.1 hk).2
      have e2 : ∑ k ∈ univ.filter (fun k => ¬ c ≤ B.price k), f k ≤ 0 := by
        have := h.sum_eq
        rw [← sum_filter_add_sum_filter_not univ (fun k => c ≤ B.price k), e1] at this
        linarith
      exact (sum_eq_zero_iff_of_nonneg fun k _ => h.nonneg k).1
        (le_antisymm e2 (sum_nonneg fun k _ => h.nonneg k)) l
        (mem_filter.2 ⟨mem_univ _, not_le.2 hl⟩)

/-- Two allocations at the same marginal price differ in revenue by price times quantity. -/
lemma Priority.pays_sub {t t' c : ℝ} {f f' : L → ℝ} (h : B.Priority t f c)
    (h' : B.Priority t' f' c) : B.pays f - B.pays f' = c * (t - t') := by
  unfold pays
  rw [← h.sum_eq, ← h'.sum_eq, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy c (B.price l) with hl | hl | hl
  · rw [h.full l hl, h'.full l hl]; ring
  · rw [hl]; ring
  · rw [h.none l hl, h'.none l hl]; ring

/-- Some marginal price fits any allocation with price priority. -/
lemma Priority.price_bounds {t c : ℝ} {f : L → ℝ} (h : B.Priority t f c) :
    B.above c ≤ t ∧ t ≤ B.atLeast c := by
  classical
  constructor
  · rw [← h.sum_eq]
    unfold above
    rw [← sum_congr rfl fun k hk => h.full k (mem_filter.1 hk).2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => h.nonneg k
  · rw [← h.sum_eq, ← sum_filter_add_sum_filter_not univ (fun k => c ≤ B.price k),
      sum_eq_zero (s := univ.filter fun k => ¬ c ≤ B.price k)
        fun k hk => h.none k (not_le.1 (mem_filter.1 hk).2), add_zero]
    exact sum_le_sum fun k _ => h.le_size k

/-- **The revenue from `t` units does not depend on how ties at the margin are rationed.** -/
lemma Priority.pays_unique {t c c' : ℝ} {f f' : L → ℝ} (h : B.Priority t f c)
    (h' : B.Priority t f' c') : B.pays f = B.pays f' := by
  have := h.pays_sub (h'.at_price h.price_bounds.1 h.price_bounds.2)
  rw [sub_self, mul_zero, sub_eq_zero] at this
  exact this

lemma Clears.priceAt {t c : ℝ} {f : L → ℝ} (h : B.Clears t f c) (ht : 0 < t) : B.IsPriceAt t c := by
  classical
  refine ⟨?_, h.toPriority.price_bounds.2⟩
  obtain ⟨l, hl, hf⟩ := h.marginal ht
  rw [← h.sum_eq]
  unfold above
  rw [← sum_congr rfl fun k hk => h.full k (mem_filter.1 hk).2]
  refine sum_lt_sum_of_subset (subset_univ _) (mem_univ l) ?_ hf fun k _ _ => h.nonneg k
  simp [hl]

/-- Revenue grows by price times quantity along a flat stretch of the aggregate bid function. -/
lemma pays_step {t t' c c₁ c₂ : ℝ} {f f' : L → ℝ} (h : B.Priority t f c₁) (h' : B.Priority t' f' c₂)
    (htt : t' ≤ t) (hflat : ∀ i, t' < i → i ≤ t → B.IsPriceAt i c) :
    B.pays f - B.pays f' = c * (t - t') := by
  rcases htt.eq_or_lt with rfl | hlt
  · rw [h.pays_unique h']; ring
  have ht := hflat t hlt le_rfl
  have ha : B.above c ≤ t' := by
    by_contra hcon
    rw [not_le] at hcon
    have := (hflat (min t (B.above c)) (lt_min hlt hcon) (min_le_left _ _)).1
    exact absurd (min_le_right t (B.above c)) (not_le.2 this)
  exact (h.at_price ht.1.le ht.2).pays_sub (h'.at_price ha (htt.trans ht.2))

variable (B)

/-- The mirror image of a book: buyback offers are cleared from the lowest price up. -/
def neg : Book L := ⟨fun l => -B.price l, B.size, B.size_nonneg⟩

end Book

end OR02
