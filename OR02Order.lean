import OR02Bridge

/-!
# O-R02, when do bids fall along the grid?

Zero-profit bids are conditional means of the value of debt. If that value does not rise with the
debt level, bids fall along the grid and every equilibrium of O-R01 comes from the auction
(`source_iff_grid_of_antitone`). If it rises strictly, bids rise along the grid, the auction would
execute them in the wrong order, and the auction of the paper has no equilibrium at all
(`no_source_of_strictMono`), although O-R01 has one.
-/

open Finset MeasureTheory

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

omit [Fintype ι] in
/-- Adding outcomes with higher values raises a conditional mean. -/
lemma cond_mean_le {A C : Finset ι} (hd : Disjoint A C) (hA : A.Nonempty) {w h : ι → ℝ}
    (hw : ∀ j, 0 < w j) {pA pU : ℝ} (h1 : pA * ∑ j ∈ A, w j = ∑ j ∈ A, w j * h j)
    (h2 : pU * ∑ j ∈ A ∪ C, w j = ∑ j ∈ A ∪ C, w j * h j) (hle : ∀ i ∈ A, ∀ j ∈ C, h i ≤ h j) :
    pA ≤ pU := by
  have hPA : 0 < ∑ j ∈ A, w j := sum_pos (fun j _ => hw j) hA
  have hPC : 0 ≤ ∑ j ∈ C, w j := sum_nonneg fun j _ => (hw j).le
  rw [sum_union hd, sum_union hd] at h2
  have h3 : ∀ j ∈ C, pA ≤ h j := fun j hj => by
    have : ∑ i ∈ A, w i * h i ≤ ∑ i ∈ A, w i * h j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle i hi j hj) (hw i).le
    rw [← sum_mul, ← h1, mul_comm] at this
    exact le_of_mul_le_mul_left this hPA
  have h4 : pA * ∑ j ∈ C, w j ≤ ∑ j ∈ C, w j * h j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h3 j hj) (hw j).le
  have : pA * (∑ j ∈ A, w j + ∑ j ∈ C, w j) ≤ pU * (∑ j ∈ A, w j + ∑ j ∈ C, w j) := by
    rw [h2, mul_add, h1]; linarith
  exact le_of_mul_le_mul_right this (by linarith)

omit [Fintype ι] in
lemma cond_mean_lt {A C : Finset ι} (hd : Disjoint A C) (hA : A.Nonempty) (hC : C.Nonempty)
    {w h : ι → ℝ} (hw : ∀ j, 0 < w j) {pA pU : ℝ} (h1 : pA * ∑ j ∈ A, w j = ∑ j ∈ A, w j * h j)
    (h2 : pU * ∑ j ∈ A ∪ C, w j = ∑ j ∈ A ∪ C, w j * h j) (hlt : ∀ i ∈ A, ∀ j ∈ C, h i < h j) :
    pA < pU := by
  have hPA : 0 < ∑ j ∈ A, w j := sum_pos (fun j _ => hw j) hA
  have hPC : 0 < ∑ j ∈ C, w j := sum_pos (fun j _ => hw j) hC
  rw [sum_union hd, sum_union hd] at h2
  have h3 : ∀ j ∈ C, pA < h j := fun j hj => by
    have : ∑ i ∈ A, w i * h i < ∑ i ∈ A, w i * h j :=
      sum_lt_sum_of_nonempty hA fun i hi => mul_lt_mul_of_pos_left (hlt i hi j hj) (hw i)
    rw [← sum_mul, ← h1, mul_comm] at this
    exact lt_of_mul_lt_mul_left this hPA.le
  have h4 : pA * ∑ j ∈ C, w j < ∑ j ∈ C, w j * h j := by
    rw [mul_sum]
    exact sum_lt_sum_of_nonempty hC fun j hj => by
      rw [mul_comm]; exact mul_lt_mul_of_pos_left (h3 j hj) (hw j)
  have : pA * (∑ j ∈ A, w j + ∑ j ∈ C, w j) < pU * (∑ j ∈ A, w j + ∑ j ∈ C, w j) := by
    rw [h2, mul_add, h1]; linarith
  exact lt_of_mul_lt_mul_right this (by linarith)

/-- Probability of debt level `j` before the private state is known. -/
noncomputable def weight (E : Economy ι X S) (π : X → ι → ℝ) (j : ι) : ℝ := ∑ x, E.μ x * π x j

lemma weight_pos {E : Economy ι X S} {π : X → ι → ℝ} (h : ∀ x j, 0 < π x j) (j : ι) :
    0 < weight E π j := by
  have hX : (univ : Finset X).Nonempty := by
    by_contra h'
    have := E.μ_sum
    rw [not_nonempty_iff_eq_empty.1 h', sum_empty] at this
    exact zero_ne_one this
  exact sum_pos (fun x _ => mul_pos (E.μ_pos x) (h x j)) hX

/-- The zero-profit condition as a conditional mean. -/
lemma zero_profit_mean {E : Economy ι X S} {P : ChoiceLaw ι} {u : ℝ → ℝ} {p : ι → ℝ}
    {π : X → ι → ℝ} (H : IsEquilibrium E P u p π) (k : ι) :
    p k * ∑ j ∈ E.accept k, weight E π j = ∑ j ∈ E.accept k, weight E π j * (E.δ * E.EQ j) := by
  have h := H.zero_profit k
  have e1 : ∑ x, E.μ x * ∑ j ∈ E.accept k, π x j = ∑ j ∈ E.accept k, weight E π j := by
    unfold weight; simp_rw [mul_sum]; exact sum_comm
  have e2 : E.δ * ∑ x, E.μ x * ∑ j ∈ E.accept k, π x j * E.EQ j
      = ∑ j ∈ E.accept k, weight E π j * (E.δ * E.EQ j) := by
    unfold weight
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  rw [e1, e2] at h; exact h

lemma accept_issue (E : Economy ι X S) {k : ι} (h : E.resid ≤ E.debt k) :
    E.accept k = univ.filter fun j => k ≤ j := by unfold Economy.accept; rw [ite_eq_left h]

lemma accept_buyback (E : Economy ι X S) {k : ι} (h : E.debt k < E.resid) :
    E.accept k = univ.filter fun j => j ≤ k := by
  unfold Economy.accept; rw [ite_eq_right (not_le.2 h)]

/-- For `k < l` on the same side the two acceptance sets are nested; the difference lies below the
smaller set for issuance and above it for buybacks. -/
lemma nested (E : Economy ι X S) {k l : ι} (hs : E.resid ≤ E.debt k ↔ E.resid ≤ E.debt l)
    (hkl : k < l) :
    (∃ C : Finset ι, C.Nonempty ∧ Disjoint (E.accept l) C ∧ E.accept k = E.accept l ∪ C ∧
        ∀ i ∈ E.accept l, ∀ j ∈ C, j < i) ∨
      ∃ C : Finset ι, C.Nonempty ∧ Disjoint (E.accept k) C ∧ E.accept l = E.accept k ∪ C ∧
        ∀ i ∈ E.accept k, ∀ j ∈ C, i < j := by
  rcases le_or_gt E.resid (E.debt k) with h | h
  · left
    rw [accept_issue E h, accept_issue E (hs.1 h)]
    refine ⟨univ.filter fun j => k ≤ j ∧ j < l, ⟨k, by simp [hkl]⟩, ?_, ?_, ?_⟩
    · rw [disjoint_filter]; intro j _ h1 h2; exact absurd h1 (not_le.2 h2.2)
    · ext j
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hj
        rcases le_or_gt l j with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨hj, h'⟩
      · rintro (h' | h')
        · exact hkl.le.trans h'
        · exact h'.1
    · intro i hi j hj
      simp only [mem_filter, mem_univ, true_and] at hi hj
      exact hj.2.trans_le hi
  · right
    have h' : E.debt l < E.resid := not_le.1 fun h' => absurd (hs.2 h') (not_le.2 h)
    rw [accept_buyback E h, accept_buyback E h']
    refine ⟨univ.filter fun j => k < j ∧ j ≤ l, ⟨l, by simp [hkl]⟩, ?_, ?_, ?_⟩
    · rw [disjoint_filter]; intro j _ h1 h2; exact absurd h1 (not_le.2 h2.1)
    · ext j
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hj
        rcases le_or_gt j k with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hj⟩
      · rintro (h' | h')
        · exact h'.trans hkl.le
        · exact h'.2
    · intro i hi j hj
      simp only [mem_filter, mem_univ, true_and] at hi hj
      exact hi.trans_lt hj.1

/-- If the expected value of debt does not rise with the debt level, zero-profit bids fall along
the grid, for issuance and for buybacks. -/
theorem price_order_of_antitone {E : Economy ι X S} {P : ChoiceLaw ι} {u : ℝ → ℝ} {p : ι → ℝ}
    {π : X → ι → ℝ} (H : IsEquilibrium E P u p π) (hpos : ∀ x j, 0 < π x j) (hQ : Antitone E.EQ) :
    PriceOrder E p := by
  intro k l _ _ hs hkl
  rcases hkl.eq_or_lt with rfl | hkl
  · exact le_rfl
  have hw := weight_pos (E := E) hpos
  have hk := zero_profit_mean H k
  have hl := zero_profit_mean H l
  have hQ' : ∀ i j, i ≤ j → E.δ * E.EQ j ≤ E.δ * E.EQ i := fun i j h =>
    mul_le_mul_of_nonneg_left (hQ h) E.δ_pos.le
  rcases nested E hs hkl with ⟨C, _, hd, hu, hlt⟩ | ⟨C, _, hd, hu, hlt⟩
  · rw [hu] at hk
    exact cond_mean_le hd (E.accept_nonempty l) hw hl hk fun i hi j hj => hQ' _ _ (hlt i hi j hj).le
  · rw [hu] at hl
    refine neg_le_neg_iff.1 (cond_mean_le (h := fun j => -(E.δ * E.EQ j)) hd (E.accept_nonempty k) hw
      (pA := -p k) (pU := -p l) ?_ ?_ fun i hi j hj => neg_le_neg (hQ' _ _ (hlt i hi j hj).le))
    · simp only [mul_neg, sum_neg_distrib, neg_mul, hk]
    · simp only [mul_neg, sum_neg_distrib, neg_mul, hl]

/-- If the expected value of debt rises strictly, so do the bids on each side. -/
theorem price_lt_of_strictMono {E : Economy ι X S} {P : ChoiceLaw ι} {u : ℝ → ℝ} {p : ι → ℝ}
    {π : X → ι → ℝ} (H : IsEquilibrium E P u p π) (hpos : ∀ x j, 0 < π x j) (hQ : StrictMono E.EQ)
    {k l : ι} (hs : E.resid ≤ E.debt k ↔ E.resid ≤ E.debt l) (hkl : k < l) : p k < p l := by
  have hw := weight_pos (E := E) hpos
  have hk := zero_profit_mean H k
  have hl := zero_profit_mean H l
  have hQ' : ∀ i j, i < j → E.δ * E.EQ i < E.δ * E.EQ j := fun i j h =>
    mul_lt_mul_of_pos_left (hQ h) E.δ_pos
  rcases nested E hs hkl with ⟨C, hC, hd, hu, hlt⟩ | ⟨C, hC, hd, hu, hlt⟩
  · rw [hu] at hk
    refine neg_lt_neg_iff.1 (cond_mean_lt (h := fun j => -(E.δ * E.EQ j)) hd (E.accept_nonempty l) hC
      hw (pA := -p l) (pU := -p k) ?_ ?_ fun i hi j hj => neg_lt_neg (hQ' _ _ (hlt i hi j hj)))
    · simp only [mul_neg, sum_neg_distrib, neg_mul, hl]
    · simp only [mul_neg, sum_neg_distrib, neg_mul, hk]
  · rw [hu] at hl
    exact cond_mean_lt hd (E.accept_nonempty k) hC hw hk hl fun i hi j hj => hQ' _ _ (hlt i hi j hj)

/-- If the expected value of debt falls strictly, so do the bids on each side. -/
theorem price_lt_of_strictAnti {E : Economy ι X S} {P : ChoiceLaw ι} {u : ℝ → ℝ} {p : ι → ℝ}
    {π : X → ι → ℝ} (H : IsEquilibrium E P u p π) (hpos : ∀ x j, 0 < π x j) (hQ : StrictAnti E.EQ)
    {k l : ι} (hs : E.resid ≤ E.debt k ↔ E.resid ≤ E.debt l) (hkl : k < l) : p l < p k := by
  have hw := weight_pos (E := E) hpos
  have hk := zero_profit_mean H k
  have hl := zero_profit_mean H l
  have hQ' : ∀ i j, i < j → E.δ * E.EQ j < E.δ * E.EQ i := fun i j h =>
    mul_lt_mul_of_pos_left (hQ h) E.δ_pos
  rcases nested E hs hkl with ⟨C, hC, hd, hu, hlt⟩ | ⟨C, hC, hd, hu, hlt⟩
  · rw [hu] at hk
    exact cond_mean_lt hd (E.accept_nonempty l) hC hw hl hk fun i hi j hj => hQ' _ _ (hlt i hi j hj)
  · rw [hu] at hl
    refine neg_lt_neg_iff.1 (cond_mean_lt (h := fun j => -(E.δ * E.EQ j)) hd (E.accept_nonempty k) hC
      hw (pA := -p k) (pU := -p l) ?_ ?_ fun i hi j hj => neg_lt_neg (hQ' _ _ (hlt i hi j hj)))
    · simp only [mul_neg, sum_neg_distrib, neg_mul, hk]
    · simp only [mul_neg, sum_neg_distrib, neg_mul, hl]

/-- **Equivalence without the order condition.** If the expected value of debt does not rise with
the debt level, equilibria of the auction and equilibria of O-R01 have the same bids on every
increment of positive size and the same choice probabilities. -/
theorem source_iff_grid_of_antitone [Nonempty ι] {E : Economy ι X S} {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ}
    (hQ : Antitone E.EQ) (p : ι → ℝ) (π : X → ι → ℝ) :
    (∃ (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
      SourceEquilibrium E M u q o ∧ Quoted E q p ∧ law M o = π) ↔
    ∃ p', (∀ k, E.inc k ≠ 0 → p k = p' k) ∧ IsEquilibrium E (choiceLaw M) u p' π := by
  rw [source_iff_grid hties hpos]
  constructor
  · rintro ⟨p', h1, h2, _⟩; exact ⟨p', h1, h2⟩
  · rintro ⟨p', h1, h2⟩
    exact ⟨p', h1, h2, price_order_of_antitone h2 (fun x j => by rw [h2.policy]; exact hpos _ _) hQ⟩

/-- **The value of debt must not rise.** If the expected value of debt rises strictly with the debt
level and two increments on the same side have positive size, no bid book is an equilibrium of the
auction. -/
theorem no_source_of_strictMono {E : Economy ι X S} {M : Measure (ι → ℝ)} [IsProbabilityMeasure M]
    (hties : NoTies M) (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ} (hQ : StrictMono E.EQ)
    {k l : ι} (hs : E.resid ≤ E.debt k ↔ E.resid ≤ E.debt l) (hkl : k < l) (hk : E.inc k ≠ 0)
    (hl : E.inc l ≠ 0) (q : Quotes L) (o : X → (ι → ℝ) → Outcome ι L) :
    ¬ SourceEquilibrium E M u q o := by
  intro H
  obtain ⟨p, h1, -, h3⟩ := source_to_grid hties hpos H
  have := price_lt_of_strictMono h1 (fun x j => by rw [h1.policy]; exact hpos _ _) hQ hs hkl
  exact absurd (h3 k l hk hl hs hkl.le) (not_le.2 this)

/-- Bids are nonnegative when debt has nonnegative value. -/
lemma price_nonneg {E : Economy ι X S} {P : ChoiceLaw ι} {u : ℝ → ℝ} {p : ι → ℝ} {π : X → ι → ℝ}
    (H : IsEquilibrium E P u p π) (hpos : ∀ x j, 0 < π x j) (hQ : ∀ j, 0 ≤ E.EQ j) (k : ι) :
    0 ≤ p k := by
  have hw := weight_pos (E := E) hpos
  have hk := zero_profit_mean H k
  have h1 : 0 < ∑ j ∈ E.accept k, weight E π j := sum_pos (fun j _ => hw j) (E.accept_nonempty k)
  have h2 : 0 ≤ ∑ j ∈ E.accept k, weight E π j * (E.δ * E.EQ j) :=
    sum_nonneg fun j _ => mul_nonneg (hw j).le (mul_nonneg E.δ_pos.le (hQ j))
  rw [← hk] at h2
  exact nonneg_of_mul_nonneg_left h2 h1

/-- Equilibrium depends on continuation values only through `β E[V]` and `δ E[Q]`. -/
theorem IsEquilibrium.transfer {S' : Type*} [Fintype S'] {E : Economy ι X S} {E' : Economy ι X S'}
    (h1 : E.debt = E'.debt) (h2 : E.b0 = E'.b0) (h3 : E.lam = E'.lam) (h4 : E.y = E'.y)
    (h5 : E.g = E'.g) (h6 : E.μ = E'.μ) (h7 : ∀ j, E.β * E.EV j = E'.β * E'.EV j)
    (h8 : ∀ j, E.δ * E.EQ j = E'.δ * E'.EQ j) {P : ChoiceLaw ι} {u : ℝ → ℝ} {p : ι → ℝ}
    {π : X → ι → ℝ} (H : IsEquilibrium E P u p π) : IsEquilibrium E' P u p π := by
  have hr : E.resid = E'.resid := by unfold Economy.resid; rw [h2, h3]
  have ha : ∀ k, E.accept k = E'.accept k := fun k => by unfold Economy.accept; rw [hr, h1]
  have hi : ∀ k, E.inc k = E'.inc k := fun k => by unfold Economy.inc; rw [hr, h1]
  refine ⟨fun x j => ?_, fun k => ?_⟩
  · have : E'.val u p x = E.val u p x := by
      funext j
      unfold Economy.val Economy.cons Economy.revenue
      rw [h7, h2, h4, h5]
      simp only [ha, hi]
    rw [this]; exact H.policy x j
  · have := H.zero_profit k
    rw [ha, h6] at this
    have e2 : E.δ * ∑ x, E'.μ x * ∑ j ∈ E'.accept k, π x j * E.EQ j
        = E'.δ * ∑ x, E'.μ x * ∑ j ∈ E'.accept k, π x j * E'.EQ j := by
      simp only [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
      linear_combination E'.μ x * π x j * h8 j
    rw [this, e2]

end OR02
