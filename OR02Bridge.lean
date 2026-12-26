import OR02Source
import OR02Chain

/-!
# O-R02, the paper's auction and the grid formulation of O-R01 are equivalent

`source_to_grid`: every equilibrium of the auction with arbitrary bid books is an equilibrium in
the sense of `OR01.IsEquilibrium`, and its bid function is constant on every increment of the grid.
`grid_to_source`: an equilibrium of O-R01 whose bids fall along the grid comes from the auction.
`source_iff_grid` combines them. `price_order_of_antitone`: the order condition holds when the
expected value of debt does not rise with the debt level.
-/

open Finset MeasureTheory

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

/-- The aggregate bid function of `q` equals `p k` on every unit of increment `k`. -/
def Quoted (E : Economy ι X S) (q : Quotes L) (p : ι → ℝ) : Prop :=
  ∀ k i, units E k - |E.inc k| < i → i ≤ units E k →
    (E.resid ≤ E.debt k → q.bid.IsPriceAt i (p k)) ∧
    (E.debt k < E.resid → q.ask.neg.IsPriceAt i (-p k))

/-- Bids fall along the grid on each side of the residual debt. Increments of size zero are
ignored. -/
def PriceOrder (E : Economy ι X S) (p : ι → ℝ) : Prop :=
  ∀ k l, E.inc k ≠ 0 → E.inc l ≠ 0 → (E.resid ≤ E.debt k ↔ E.resid ≤ E.debt l) → k ≤ l → p l ≤ p k

lemma units_issue (E : Economy ι X S) {k : ι} (h : E.resid ≤ E.debt k) :
    units E k = E.debt k - E.resid := abs_of_nonneg (sub_nonneg.2 h)

lemma units_buyback (E : Economy ι X S) {k : ι} (h : E.debt k < E.resid) :
    units E k = E.resid - E.debt k := by
  unfold units; rw [abs_of_neg (sub_neg.2 h), neg_sub]

/-- The `i`-th unit sold belongs to increment `k` exactly when the final debt is in `accept k`. -/
lemma event_issue (E : Economy ι X S) {k : ι} (h : E.resid ≤ E.debt k) {i : ℝ}
    (h1 : units E k - |E.inc k| < i) (h2 : i ≤ units E k) (j : ι) :
    i ≤ E.debt j - E.resid ↔ j ∈ E.accept k := by
  rw [units_issue E h] at h1 h2
  rw [abs_inc_issue E h] at h1
  unfold Economy.inc at h1
  rw [ite_eq_left h] at h1
  unfold Economy.accept
  rw [ite_eq_left h]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hj
    by_contra hlt
    rw [not_le] at hlt
    have : E.debt j ≤ (univ.filter (fun j => j < k)).fold max E.resid E.debt := by
      rw [le_fold_max]; exact Or.inr ⟨j, by simp [hlt], le_rfl⟩
    linarith
  · intro hj
    have := E.debt_mono.monotone hj
    linarith

lemma event_buyback (E : Economy ι X S) {k : ι} (h : E.debt k < E.resid) {i : ℝ}
    (h1 : units E k - |E.inc k| < i) (h2 : i ≤ units E k) (j : ι) :
    i ≤ E.resid - E.debt j ↔ j ∈ E.accept k := by
  rw [units_buyback E h] at h1 h2
  rw [abs_inc_buyback E h] at h1
  unfold Economy.inc at h1
  rw [ite_eq_right (not_le.2 h)] at h1
  unfold Economy.accept
  rw [ite_eq_right (not_le.2 h)]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hj
    by_contra hlt
    rw [not_le] at hlt
    have : (univ.filter (fun j => k < j)).fold min E.resid E.debt ≤ E.debt j := by
      rw [fold_min_le]; exact Or.inr ⟨j, by simp [hlt], le_rfl⟩
    linarith
  · intro hj
    have := E.debt_mono.monotone hj
    linarith

/-- Receipts from a decision that clears the auction are the pay-as-bid revenue of O-R01. -/
lemma cash_eq_revenue {E : Economy ι X S} {q : Quotes L} {p : ι → ℝ} (hq : Quoted E q p)
    {o : Outcome ι L} (ho : Feasible E q o) : cash q o = E.revenue p o.debt := by
  unfold Economy.revenue cash
  rw [accept_eq_before]
  rcases ho with ⟨h, hc, hz⟩ | ⟨h, hc, hz⟩
  · have hz' : ∑ l, q.ask.price l * o.bought l = 0 := sum_eq_zero fun l _ => by rw [hz l, mul_zero]
    rw [hz', sub_zero]
    have hc' := hc.toPriority
    rw [← units_issue E h] at hc'
    have := pays_chain E q.bid p True (fun k hk i h1 h2 => (hq k i h1 h2).1 (hk.2 trivial))
      o.debt (by simp [h]) hc'
    unfold Book.pays at this
    rw [this]
    refine sum_congr rfl fun k hk => ?_
    rw [abs_inc_issue E]
    rcases mem_insert.1 hk with rfl | hk
    · exact h
    · exact (same_side hk).2 h
  · have hz' : ∑ l, q.bid.price l * o.sold l = 0 := sum_eq_zero fun l _ => by rw [hz l, mul_zero]
    rw [hz', zero_sub]
    have hc' := hc.toPriority
    rw [← units_buyback E h] at hc'
    have := pays_chain E q.ask.neg (fun k => -p k) False
      (fun k hk i h1 h2 => (hq k i h1 h2).2 (not_le.1 hk.1)) o.debt (by simp [h]) hc'
    unfold Book.pays Book.neg at this
    simp only [neg_mul, sum_neg_distrib] at this
    rw [this, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [abs_inc_buyback E]
    · ring
    rcases mem_insert.1 hk with rfl | hk
    · exact h
    · exact not_le.1 fun h' => absurd ((same_side hk).1 h') (not_le.2 h)

/-- Receipts depend on the decision only through the final debt. -/
lemma cash_unique {E : Economy ι X S} {q : Quotes L} {o o' : Outcome ι L} (ho : Feasible E q o)
    (ho' : Feasible E q o') (hd : o.debt = o'.debt) : cash q o = cash q o' := by
  unfold cash
  rcases ho with ⟨h, hc, hz⟩ | ⟨h, hc, hz⟩ <;> rcases ho' with ⟨h', hc', hz'⟩ | ⟨h', hc', hz'⟩
  · rw [← hd] at hc'
    have := hc.toPriority.pays_unique hc'.toPriority
    unfold Book.pays at this
    simp only [hz, hz', mul_zero, sum_const_zero, this]
  · rw [← hd] at h'; exact absurd h (not_le.2 h')
  · rw [← hd] at h'; exact absurd h' (not_le.2 h)
  · rw [← hd] at hc'
    have := hc.toPriority.pays_unique hc'.toPriority
    unfold Book.pays Book.neg at this
    simp only [neg_mul, sum_neg_distrib, neg_inj] at this
    simp only [hz, hz', mul_zero, sum_const_zero, this]

lemma neg_total (B : Book L) : B.neg.total = B.total := rfl

/-- Every debt level is available when enough is bid. -/
lemma exists_feasible {E : Economy ι X S} {q : Quotes L} (h1 : ∀ j, E.debt j - E.resid ≤ q.bid.total)
    (h2 : ∀ j, E.resid - E.debt j ≤ q.ask.total) (j : ι) : ∃ o, Feasible E q o ∧ o.debt = j := by
  rcases le_or_gt E.resid (E.debt j) with h | h
  · obtain ⟨f, c, hf⟩ := q.bid.exists_clears (sub_nonneg.2 h) (h1 j)
    exact ⟨⟨j, f, fun _ => 0, c⟩, Or.inl ⟨h, hf, fun _ => rfl⟩, rfl⟩
  · obtain ⟨f, c, hf⟩ := q.ask.neg.exists_clears (sub_nonneg.2 h.le) (h2 j)
    exact ⟨⟨j, fun _ => 0, f, -c⟩, Or.inr ⟨h, by simpa using hf, fun _ => rfl⟩, rfl⟩

/-- In every equilibrium of the auction the debt level has the choice probabilities of some value
vector. -/
lemma law_eq {E : Economy ι X S} {M : Measure (ι → ℝ)} (hties : NoTies M) {u : ℝ → ℝ} {q : Quotes L}
    {o : X → (ι → ℝ) → Outcome ι L} (H : SourceEquilibrium E M u q o) (x : X) (w : ι → ℝ)
    (hw : ∀ o', Feasible E q o' →
      u (E.y - E.g x - E.b0 + cash q o') + E.β * E.EV o'.debt = w o'.debt) (j : ι) :
    law M o x j = choiceLaw M w j := by
  refine real_eq_choiceLaw hties w (fun ε => (o x ε).debt) (fun ε i => ?_) j
  obtain ⟨o', ho', rfl⟩ := exists_feasible H.covers_bid H.covers_ask i
  have := H.optimal x ε o' ho'
  unfold payoff at this
  rwa [hw o' ho', hw _ (H.clears x ε)] at this

/-- **From the auction to the grid.** Whatever books investors submit, an equilibrium of the
auction is an equilibrium in the sense of O-R01, with the same policy; the aggregate bid function
is constant on every increment and bids fall along the grid. -/
theorem source_to_grid {E : Economy ι X S} {M : Measure (ι → ℝ)} [IsProbabilityMeasure M]
    (hties : NoTies M) (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ} {q : Quotes L}
    {o : X → (ι → ℝ) → Outcome ι L} (H : SourceEquilibrium E M u q o) :
    ∃ p, IsEquilibrium E (choiceLaw M) u p (law M o) ∧ Quoted E q p ∧ PriceOrder E p := by
  classical
  -- all debt levels have positive probability
  have hlaw : ∀ x j, 0 < law M o x j := fun x j => by
    choose O hO hOd using exists_feasible H.covers_bid H.covers_ask
    rw [law_eq hties H x (fun j => u (E.y - E.g x - E.b0 + cash q (O j)) + E.β * E.EV j)
      (fun o' ho' => by rw [cash_unique ho' (hO o'.debt) (hOd _).symm]) j]
    exact hpos _ _
  have hden : ∀ k, 0 < ∑ x, E.μ x * ∑ j ∈ E.accept k, law M o x j := fun k => by
    have hX : (univ : Finset X).Nonempty := by
      by_contra h
      have := E.μ_sum
      rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at this
      exact zero_ne_one this
    exact sum_pos (fun x _ => mul_pos (E.μ_pos x)
      (sum_pos (fun j _ => hlaw x j) (E.accept_nonempty k))) hX
  set p : ι → ℝ := fun k => (E.δ * ∑ x, E.μ x * ∑ j ∈ E.accept k, law M o x j * E.EQ j) /
    ∑ x, E.μ x * ∑ j ∈ E.accept k, law M o x j with hp
  have hquoted : Quoted E q p := by
    intro k i h1 h2
    have h0 : 0 < i := by
      have : 0 ≤ units E k - |E.inc k| := by
        rw [units_split, add_sub_cancel_left]; exact sum_nonneg fun _ _ => abs_nonneg _
      linarith
    constructor
    · intro hk
      have hev : ∀ x, {ε | i ≤ E.debt (o x ε).debt - E.resid} = {ε | (o x ε).debt ∈ E.accept k} :=
        fun x => Set.ext fun ε => event_issue E hk h1 h2 _
      obtain ⟨c, hc⟩ := q.bid.exists_priceAt h0
        ((h2.trans_eq (units_issue E hk)).trans (H.covers_bid k))
      have hz := H.bid_profit i c hc
      simp only [hev, real_mem M _ (H.measurable _), integral_mem M _ (H.measurable _)] at hz
      have : c = p k := by rw [hp]; exact (eq_div_iff (hden k).ne').2 hz
      rw [← this]; exact hc
    · intro hk
      have hev : ∀ x, {ε | i ≤ E.resid - E.debt (o x ε).debt} = {ε | (o x ε).debt ∈ E.accept k} :=
        fun x => Set.ext fun ε => event_buyback E hk h1 h2 _
      obtain ⟨c, hc⟩ := q.ask.neg.exists_priceAt h0
        ((h2.trans_eq (units_buyback E hk)).trans (H.covers_ask k))
      have hz := H.ask_profit i (-c) (by rwa [neg_neg])
      simp only [hev, real_mem M _ (H.measurable _), integral_mem M _ (H.measurable _)] at hz
      have : -c = p k := by rw [hp]; exact (eq_div_iff (hden k).ne').2 hz
      rw [← this, neg_neg]; exact hc
  refine ⟨p, ⟨fun x j => ?_, fun k => div_mul_cancel₀ _ (hden k).ne'⟩, hquoted, ?_⟩
  · refine law_eq hties H x _ (fun o' ho' => ?_) j
    unfold Economy.val Economy.cons
    rw [cash_eq_revenue hquoted ho']
  · intro k l hk hl hside hkl
    have hk' : units E k - |E.inc k| < units E k := by linarith [abs_pos.2 hk]
    have hl' : units E l - |E.inc l| < units E l := by linarith [abs_pos.2 hl]
    rcases le_or_gt E.resid (E.debt k) with h | h
    · have h' := hside.1 h
      refine ((hquoted k _ hk' le_rfl).1 h).antitone ((hquoted l _ hl' le_rfl).1 h') ?_
      rw [units_issue E h, units_issue E h']
      linarith [E.debt_mono.monotone hkl]
    · have h' : E.debt l < E.resid := not_le.1 fun h' => absurd (hside.2 h') (not_le.2 h)
      have := ((hquoted l _ hl' le_rfl).2 h').antitone ((hquoted k _ hk' le_rfl).2 h) (by
        rw [units_buyback E h, units_buyback E h']
        linarith [E.debt_mono.monotone hkl])
      linarith

/-- Bids of size `inc k` at price `p k`: buy bids for new debt, sell offers for buybacks. -/
noncomputable def gridQuotes (E : Economy ι X S) (p : ι → ℝ) : Quotes ι where
  bid := ⟨p, fun k => if E.resid ≤ E.debt k then |E.inc k| else 0, fun k => by
    split_ifs; exacts [abs_nonneg _, le_rfl]⟩
  ask := ⟨p, fun k => if E.resid ≤ E.debt k then 0 else |E.inc k|, fun k => by
    split_ifs; exacts [le_rfl, abs_nonneg _]⟩

lemma mem_before_issue {E : Economy ι X S} {k l : ι} (hk : E.resid ≤ E.debt k) :
    l ∈ E.before k ↔ E.resid ≤ E.debt l ∧ l < k := by rw [E.before_issue hk]; simp

lemma mem_before_buyback {E : Economy ι X S} {k l : ι} (hk : E.debt k < E.resid) :
    l ∈ E.before k ↔ E.debt l < E.resid ∧ k < l := by rw [E.before_buyback hk]; simp

lemma gridQuotes_quoted {E : Economy ι X S} {p : ι → ℝ} (hp : PriceOrder E p) :
    Quoted E (gridQuotes E p) p := by
  intro k i h1 h2
  constructor
  · intro hk
    refine priceAt_chain E (gridQuotes E p).bid True (fun k hk => ?_) (fun k hk => ?_)
      (fun k l hk hk0 hl hl0 => ?_) (fun k l hk hk0 hl0 hlt => ?_) k (by simp [hk]) i h1 h2
    · simp only [gridQuotes, ite_eq_left (hk.2 trivial)]
    · simp only [gridQuotes, ite_eq_right (fun h => hk ⟨fun _ => trivial, fun _ => h⟩)]
    · have hk' := hk.2 trivial
      have hl' := (mem_before_issue hk').1 hl
      simp only [gridQuotes, ite_eq_left hk', ite_eq_left hl'.1, ne_eq, abs_eq_zero] at hk0 hl0
      exact hp l k hl0 hk0 (by simp [hk', hl'.1]) hl'.2.le
    · have hk' := hk.2 trivial
      have hl' : E.resid ≤ E.debt l := by
        by_contra h; simp only [gridQuotes, ite_eq_right h, ne_eq, not_true] at hl0
      simp only [gridQuotes, ite_eq_left hk', ite_eq_left hl', ne_eq, abs_eq_zero] at hk0 hl0
      refine (mem_before_issue hk').2 ⟨hl', not_le.1 fun h => ?_⟩
      exact absurd (hp k l hk0 hl0 (by simp [hk', hl']) h) (not_le.2 hlt)
  · intro hk
    refine priceAt_chain E (gridQuotes E p).ask.neg False (fun k hk => ?_) (fun k hk => ?_)
      (fun k l hk hk0 hl hl0 => ?_) (fun k l hk hk0 hl0 hlt => ?_) k (by simp [hk]) i h1 h2
    · simp only [gridQuotes, Book.neg, ite_eq_right hk.1]
    · have : E.resid ≤ E.debt k := by by_contra h; exact hk ⟨h, False.elim⟩
      simp only [gridQuotes, Book.neg, ite_eq_left this]
    · have hk' := not_le.1 hk.1
      have hl' := (mem_before_buyback hk').1 hl
      simp only [gridQuotes, Book.neg, ite_eq_right hk.1, ite_eq_right (not_le.2 hl'.1), ne_eq,
        abs_eq_zero] at hk0 hl0
      have := hp k l hk0 hl0 (by simp [not_le.2 hk', not_le.2 hl'.1]) hl'.2.le
      simp only [gridQuotes, Book.neg]
      linarith
    · have hk' := not_le.1 hk.1
      have hl' : E.debt l < E.resid := by
        by_contra h; simp only [gridQuotes, Book.neg, ite_eq_left (not_lt.1 h), ne_eq, not_true] at hl0
      simp only [gridQuotes, Book.neg, ite_eq_right hk.1, ite_eq_right (not_le.2 hl'), ne_eq,
        abs_eq_zero] at hk0 hl0
      simp only [gridQuotes, Book.neg, neg_lt_neg_iff] at hlt
      refine (mem_before_buyback hk').2 ⟨hl', not_le.1 fun h => ?_⟩
      exact absurd (hp l k hl0 hk0 (by simp [not_le.2 hk', not_le.2 hl']) h) (not_le.2 hlt)

lemma gridQuotes_covers_bid (E : Economy ι X S) (p : ι → ℝ) (j : ι) :
    E.debt j - E.resid ≤ (gridQuotes E p).bid.total := by
  rcases le_or_gt E.resid (E.debt j) with h | h
  · rw [← units_issue E h, units_eq]
    unfold Book.total
    refine (sum_congr rfl fun k hk => ?_).trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun k _ _ => (gridQuotes E p).bid.size_nonneg k)
    have : E.resid ≤ E.debt k := by
      rcases mem_insert.1 hk with rfl | hk
      · exact h
      · exact (same_side hk).2 h
    simp only [gridQuotes, ite_eq_left this]
  · exact (sub_neg.2 h).le.trans (sum_nonneg fun k _ => (gridQuotes E p).bid.size_nonneg k)

lemma gridQuotes_covers_ask (E : Economy ι X S) (p : ι → ℝ) (j : ι) :
    E.resid - E.debt j ≤ (gridQuotes E p).ask.total := by
  rcases lt_or_ge (E.debt j) E.resid with h | h
  · rw [← units_buyback E h, units_eq]
    unfold Book.total
    refine (sum_congr rfl fun k hk => ?_).trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun k _ _ => (gridQuotes E p).ask.size_nonneg k)
    have : ¬ E.resid ≤ E.debt k := by
      rcases mem_insert.1 hk with rfl | hk
      · exact not_le.2 h
      · exact fun h' => absurd ((same_side hk).1 h') (not_le.2 h)
    simp only [gridQuotes, ite_eq_right this]
  · exact (sub_nonpos.2 h).trans (sum_nonneg fun k _ => (gridQuotes E p).ask.size_nonneg k)

/-- A unit that can be sold belongs to an increment. -/
lemma unit_in_issue (E : Economy ι X S) {i : ℝ} (h0 : 0 < i) (j : ι) (hj : i ≤ E.debt j - E.resid) :
    ∃ k, E.resid ≤ E.debt k ∧ units E k - |E.inc k| < i ∧ i ≤ units E k := by
  classical
  have hne : (univ.filter fun k => i ≤ E.debt k - E.resid).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨k, hk, hmin⟩ := exists_min_image _ id hne
  simp only [mem_filter, mem_univ, true_and, id] at hk hmin
  have hr : E.resid ≤ E.debt k := by linarith
  refine ⟨k, hr, ?_, by rwa [units_issue E hr]⟩
  rw [units_issue E hr, abs_inc_issue E hr]
  unfold Economy.inc
  rw [ite_eq_left hr]
  have : (univ.filter (fun j => j < k)).fold max E.resid E.debt < i + E.resid := by
    rw [fold_max_lt]
    refine ⟨by linarith, fun l hl => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hl
    by_contra h
    exact absurd (hmin l (by linarith)) (not_le.2 hl)
  linarith

lemma unit_in_buyback (E : Economy ι X S) {i : ℝ} (h0 : 0 < i) (j : ι)
    (hj : i ≤ E.resid - E.debt j) :
    ∃ k, E.debt k < E.resid ∧ units E k - |E.inc k| < i ∧ i ≤ units E k := by
  classical
  have hne : (univ.filter fun k => i ≤ E.resid - E.debt k).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image _ id hne
  simp only [mem_filter, mem_univ, true_and, id] at hk hmax
  have hr : E.debt k < E.resid := by linarith
  refine ⟨k, hr, ?_, by rwa [units_buyback E hr]⟩
  rw [units_buyback E hr, abs_inc_buyback E hr]
  unfold Economy.inc
  rw [ite_eq_right (not_le.2 hr)]
  have : E.resid - i < (univ.filter (fun j => k < j)).fold min E.resid E.debt := by
    rw [lt_fold_min]
    refine ⟨by linarith, fun l hl => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hl
    by_contra h
    exact absurd (hmax l (by linarith)) (not_le.2 hl)
  linarith

/-- **From the grid to the auction.** An equilibrium of O-R01 whose bids fall along the grid is an
equilibrium of the auction in which investors bid for the increments. -/
theorem grid_to_source [Nonempty ι] {E : Economy ι X S} {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) {u : ℝ → ℝ} {p : ι → ℝ} {π : X → ι → ℝ}
    (H : IsEquilibrium E (choiceLaw M) u p π) (hord : PriceOrder E p) :
    ∃ (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
      SourceEquilibrium E M u q o ∧ Quoted E q p ∧ law M o = π := by
  classical
  set q := gridQuotes E p with hq
  have hquoted : Quoted E q p := gridQuotes_quoted hord
  have c1 := gridQuotes_covers_bid E p
  have c2 := gridQuotes_covers_ask E p
  choose O hO hOd using exists_feasible c1 c2
  choose J hJ hJm using fun x => exists_best (E.val u p x)
  have hpay : ∀ x ε o', Feasible E q o' → payoff E u q x ε o' = E.val u p x o'.debt + ε o'.debt :=
    fun x ε o' ho' => by
      unfold payoff Economy.val Economy.cons; rw [cash_eq_revenue hquoted ho']
  have hlaw : law M (fun x ε => O (J x ε)) = π := by
    funext x j
    unfold law
    simp only [hOd]
    rw [real_eq_choiceLaw hties _ (J x) (hJ x) j, H.policy]
  have hm : ∀ x j, MeasurableSet {ε | (O (J x ε)).debt = j} := fun x j => by
    simp only [hOd]; exact hJm x j
  have hl : ∀ x j, M.real {ε | (O (J x ε)).debt = j} = π x j := fun x j => by rw [← hlaw]; rfl
  refine ⟨q, fun x ε => O (J x ε), ⟨c1, c2, hm, fun x ε => hO _, fun x ε o' ho' => ?_,
    fun i c hc => ?_, fun i c hc => ?_⟩, hquoted, hlaw⟩
  · rw [hpay x ε o' ho', hpay x ε _ (hO _), hOd]
    exact hJ x ε _
  · have h0 : 0 < i := (Book.above_nonneg c).trans_lt hc.1
    by_cases hj : ∃ j, i ≤ E.debt j - E.resid
    · obtain ⟨k, hk, h1, h2⟩ := unit_in_issue E h0 _ hj.choose_spec
      have hev : ∀ x, {ε | i ≤ E.debt (O (J x ε)).debt - E.resid}
          = {ε | (O (J x ε)).debt ∈ E.accept k} := fun x =>
        Set.ext fun ε => event_issue E hk h1 h2 _
      rw [hc.unique ((hquoted k i h1 h2).1 hk)]
      simp only [hev, real_mem M (fun ε => (O (J _ ε)).debt) (hm _),
        integral_mem M (fun ε => (O (J _ ε)).debt) (hm _), hl]
      exact H.zero_profit k
    · push Not at hj
      have : ∀ x, {ε | i ≤ E.debt (O (J x ε)).debt - E.resid} = ∅ := fun x =>
        Set.eq_empty_of_forall_notMem fun ε h => absurd h (not_le.2 (hj _))
      simp [this]
  · have h0 : 0 < i := (Book.above_nonneg _).trans_lt hc.1
    by_cases hj : ∃ j, i ≤ E.resid - E.debt j
    · obtain ⟨k, hk, h1, h2⟩ := unit_in_buyback E h0 _ hj.choose_spec
      have hev : ∀ x, {ε | i ≤ E.resid - E.debt (O (J x ε)).debt}
          = {ε | (O (J x ε)).debt ∈ E.accept k} := fun x =>
        Set.ext fun ε => event_buyback E hk h1 h2 _
      rw [neg_inj.1 (hc.unique ((hquoted k i h1 h2).2 hk))]
      simp only [hev, real_mem M (fun ε => (O (J _ ε)).debt) (hm _),
        integral_mem M (fun ε => (O (J _ ε)).debt) (hm _), hl]
      exact H.zero_profit k
    · push Not at hj
      have : ∀ x, {ε | i ≤ E.resid - E.debt (O (J x ε)).debt} = ∅ := fun x =>
        Set.eq_empty_of_forall_notMem fun ε h => absurd h (not_le.2 (hj _))
      simp [this]

/-- Bids on increments of size zero have no effect on values. -/
lemma val_congr {E : Economy ι X S} {p p' : ι → ℝ} (h : ∀ k, E.inc k ≠ 0 → p k = p' k)
    (u : ℝ → ℝ) (x : X) : E.val u p x = E.val u p' x := by
  funext j
  unfold Economy.val Economy.cons Economy.revenue
  have : ∀ k, p k * E.inc k = p' k * E.inc k := fun k => by
    by_cases hk : E.inc k = 0
    · rw [hk, mul_zero, mul_zero]
    · rw [h k hk]
  simp only [this]

lemma Quoted.congr {E : Economy ι X S} {q : Quotes L} {p p' : ι → ℝ} (hq : Quoted E q p)
    (h : ∀ k, E.inc k ≠ 0 → p k = p' k) : Quoted E q p' := by
  intro k i h1 h2
  have : E.inc k ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith
  rw [← h k this]; exact hq k i h1 h2

lemma Quoted.unique {E : Economy ι X S} {q : Quotes L} {p p' : ι → ℝ} (hq : Quoted E q p)
    (hq' : Quoted E q p') (k : ι) (hk : E.inc k ≠ 0) : p k = p' k := by
  have h1 : units E k - |E.inc k| < units E k := by linarith [abs_pos.2 hk]
  rcases le_or_gt E.resid (E.debt k) with h | h
  · exact ((hq k _ h1 le_rfl).1 h).unique ((hq' k _ h1 le_rfl).1 h)
  · exact neg_inj.1 (((hq k _ h1 le_rfl).2 h).unique ((hq' k _ h1 le_rfl).2 h))

/-- **Equivalence.** Bids `p` on the increments and choice probabilities `π` come from an
equilibrium of the auction exactly when they are an equilibrium of O-R01 with bids that fall along
the grid. Prices of increments of size zero are irrelevant and may be adjusted. -/
theorem source_iff_grid [Nonempty ι] {E : Economy ι X S} {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ}
    (p : ι → ℝ) (π : X → ι → ℝ) :
    (∃ (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
      SourceEquilibrium E M u q o ∧ Quoted E q p ∧ law M o = π) ↔
    ∃ p', (∀ k, E.inc k ≠ 0 → p k = p' k) ∧ IsEquilibrium E (choiceLaw M) u p' π ∧
      PriceOrder E p' := by
  constructor
  · rintro ⟨q, o, H, hq, rfl⟩
    obtain ⟨p', h1, h2, h3⟩ := source_to_grid hties hpos H
    exact ⟨p', hq.unique h2, h1, h3⟩
  · rintro ⟨p', h, h1, h2⟩
    obtain ⟨q, o, h3, h4, h5⟩ := grid_to_source hties h1 h2
    exact ⟨q, o, h3, h4.congr fun k hk => (h k hk).symm, h5⟩

end OR02
