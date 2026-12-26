import OR01Family

/-!
# O-R01, the likelihood ratio assumption of the paper, and market clearing
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

/-- A strictly increasing additive function on the reals is linear with positive slope. -/
lemma strictMono_additive {h : ℝ → ℝ} (hm : StrictMono h) (ha : ∀ s t, h (s + t) = h s + h t) :
    0 < h 1 ∧ ∀ t, h t = h 1 * t := by
  let g : ℝ →+ ℝ := AddMonoidHom.mk' h ha
  have h0 : h 0 = 0 := g.map_zero
  have h1 : 0 < h 1 := by rw [← h0]; exact hm one_pos
  have hq : ∀ q : ℚ, h q = q * h 1 := fun q => by
    have := map_ratCast_smul g ℝ ℝ q (1 : ℝ)
    simpa [g] using this
  refine ⟨h1, fun t => ?_⟩
  rcases lt_trichotomy (h t) (h 1 * t) with h2 | h2 | h2
  · exfalso
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn ((div_lt_iff₀' h1).2 h2)
    have := hm q2
    rw [hq] at this
    rw [div_lt_iff₀ h1] at q1
    linarith
  · exact h2
  · exfalso
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn ((lt_div_iff₀' h1).2 h2)
    have := hm q1
    rw [hq] at this
    rw [lt_div_iff₀ h1] at q2
    linarith

/-- With at least three debt levels the likelihood ratio assumption of Section 4.2 is the logit
model: `f (V_i - V_j)` for all pairs forces `f` to be exponential. -/
theorem RatioLaw.eq_logit {P : ChoiceLaw ι} {f : ℝ → ℝ} (hP : RatioLaw P f)
    (h3 : 3 ≤ Fintype.card ι) : ∃ κ > 0, P = logit κ ∧ ∀ t, f t = Real.exp (κ * t) := by
  obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.1 h3
  have hf : ∀ s t, f (s + t) = f s * f t := by
    intro s t
    let v : ι → ℝ := fun a => if a = i then s + t else if a = j then t else 0
    have vi : v i = s + t := by simp [v]
    have vj : v j = t := by simp [v, hij.symm]
    have vk : v k = 0 := by simp [v, hik.symm, hjk.symm]
    have h1 := hP.ratio v i j
    have h2 := hP.ratio v j k
    have h3 := hP.ratio v i k
    rw [vi, vj] at h1; rw [vj, vk] at h2; rw [vi, vk] at h3
    rw [show s + t - t = s by ring] at h1
    rw [sub_zero] at h2 h3
    rw [← h1, ← h2, ← h3]
    have := (hP.pos v j).ne'; have := (hP.pos v k).ne'
    field_simp
  have hfpos : ∀ t, 0 < f t := fun t => by
    have := hP.ratio (fun a => if a = i then t else 0) i j
    simp only [hij.symm, ite_true, ite_false, sub_zero] at this
    rw [← this]; exact div_pos (hP.pos _ _) (hP.pos _ _)
  obtain ⟨hκ, hlin⟩ := strictMono_additive (h := fun t => Real.log (f t))
    (fun a b hab => Real.log_lt_log (hfpos a) (hP.mono hab))
    (fun s t => by rw [hf, Real.log_mul (hfpos s).ne' (hfpos t).ne'])
  have hexp : ∀ t, f t = Real.exp (Real.log (f 1) * t) := fun t => by
    rw [← hlin t, Real.exp_log (hfpos t)]
  refine ⟨Real.log (f 1), hκ, ?_, hexp⟩
  funext v a
  have : Nonempty ι := ⟨i⟩
  unfold logit
  rw [eq_div_iff (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne', mul_sum]
  have : ∀ b ∈ (univ : Finset ι), P v a * Real.exp (Real.log (f 1) * v b)
      = P v b * Real.exp (Real.log (f 1) * v a) := by
    intro b _
    have h1 := hP.ratio v a b
    rw [hexp, div_eq_iff (hP.pos v b).ne', mul_sub, Real.exp_sub] at h1
    rw [h1]
    have := (Real.exp_pos (Real.log (f 1) * v b)).ne'
    field_simp
  rw [sum_congr rfl this, ← sum_mul, hP.sum_one, one_mul]

/-- **The conjecture under the paper's own noise assumption.** Finite debt grid with at least
three points, any distribution of spending with finitely many values, the likelihood ratio
assumption of Section 4.2, CRRA utility. If consumption is positive at every bid schedule that
could break even, there is `ε > 0` such that for all `0 ≤ γ < ε` exactly one equilibrium exists. -/
theorem conjecture_ratio_crra (E : Economy ι X S) (h3 : 3 ≤ Fintype.card ι) {P : ChoiceLaw ι}
    {f : ℝ → ℝ} (hP : RatioLaw P f) (hpos : ∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E P (crra γ) e.1 e.2 := by
  obtain ⟨κ, hκ, rfl, -⟩ := hP.eq_logit h3
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact crra_existsUnique E hκ.le hpos

/-- The same for CARA utility, where no condition on consumption is needed. -/
theorem conjecture_ratio_cara (E : Economy ι X S) (h3 : 3 ≤ Fintype.card ι) {P : ChoiceLaw ι}
    {f : ℝ → ℝ} (hP : RatioLaw P f) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E P (cara γ) e.1 e.2 := by
  obtain ⟨κ, hκ, rfl, -⟩ := hP.eq_logit h3
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact cara_existsUnique E hκ.le

namespace Economy

variable (E : Economy ι X S)

/-- Units executed when the final debt is `b_j`. -/
noncomputable def quantity (j : ι) : ℝ := ∑ k ∈ univ.filter (fun k => j ∈ E.accept k), E.inc k

lemma quantity_issue (j : ι) (hj : E.resid ≤ E.debt j) : E.quantity j = E.debt j - E.resid := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
  have hset : univ.filter (fun k => j ∈ E.accept k) = insert j (E.before j) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, before]
    constructor
    · intro h; by_cases hk : k = j
      · exact Or.inl hk
      · exact Or.inr ⟨h, hk⟩
    · rintro (rfl | h)
      · exact E.self_mem_accept _
      · exact h.1
  have hnot : j ∉ E.before j := by simp [before]
  unfold quantity
  rw [hset, sum_insert hnot]
  have hinc : E.inc j = E.debt j - (univ.filter (fun i => i < j)).fold max E.resid E.debt := by
    unfold inc; rw [ite_eq_left hj]
  by_cases hne : (E.before j).Nonempty
  · obtain ⟨i, hi, hmax⟩ := (E.before j).exists_max_image id hne
    rw [E.before_issue hj] at hi hmax
    simp only [mem_filter, mem_univ, true_and, id] at hi hmax
    have hfold : (univ.filter (fun i => i < j)).fold max E.resid E.debt = E.debt i := by
      apply le_antisymm
      · rw [fold_max_le]
        refine ⟨hi.1, fun a ha => ?_⟩
        simp only [mem_filter, mem_univ, true_and] at ha
        by_cases h : E.resid ≤ E.debt a
        · exact E.debt_mono.monotone (hmax a ⟨h, ha⟩)
        · exact (not_le.1 h).le.trans hi.1
      · rw [le_fold_max]
        exact Or.inr ⟨i, by simp [hi.2], le_rfl⟩
    have hbef : E.before j = univ.filter (fun k => i ∈ E.accept k) := by
      rw [E.before_issue hj]
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_accept]
      constructor
      · intro h; exact Or.inl ⟨h.1, hmax k h⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans_lt hi.2⟩
        · exact absurd (hi.1.trans (E.debt_mono.monotone h.2)) (not_le.2 h.1)
    have := ih i hi.2 hi.1
    unfold quantity at this
    rw [hbef, this, hinc, hfold]; ring
  · rw [not_nonempty_iff_eq_empty] at hne
    have hfold : (univ.filter (fun i => i < j)).fold max E.resid E.debt = E.resid := by
      apply le_antisymm
      · rw [fold_max_le]
        refine ⟨le_rfl, fun a ha => ?_⟩
        simp only [mem_filter, mem_univ, true_and] at ha
        by_contra h
        have : a ∈ E.before j := by
          rw [E.before_issue hj]; simp [ha, (not_le.1 h).le]
        rw [hne] at this; simp at this
      · rw [le_fold_max]; exact Or.inl le_rfl
    rw [hne, sum_empty, hinc, hfold]; ring

lemma quantity_buyback (j : ι) (hj : E.debt j < E.resid) : E.quantity j = E.debt j - E.resid := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
  have hset : univ.filter (fun k => j ∈ E.accept k) = insert j (E.before j) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, before]
    constructor
    · intro h; by_cases hk : k = j
      · exact Or.inl hk
      · exact Or.inr ⟨h, hk⟩
    · rintro (rfl | h)
      · exact E.self_mem_accept _
      · exact h.1
  have hnot : j ∉ E.before j := by simp [before]
  unfold quantity
  rw [hset, sum_insert hnot]
  have hinc : E.inc j = E.debt j - (univ.filter (fun i => j < i)).fold min E.resid E.debt := by
    unfold inc; rw [ite_eq_right (not_le.2 hj)]
  by_cases hne : (E.before j).Nonempty
  · obtain ⟨i, hi, hmin⟩ := (E.before j).exists_min_image id hne
    rw [E.before_buyback hj] at hi hmin
    simp only [mem_filter, mem_univ, true_and, id] at hi hmin
    have hfold : (univ.filter (fun i => j < i)).fold min E.resid E.debt = E.debt i := by
      apply le_antisymm
      · rw [fold_min_le]
        exact Or.inr ⟨i, by simp [hi.2], le_rfl⟩
      · rw [le_fold_min]
        refine ⟨hi.1.le, fun a ha => ?_⟩
        simp only [mem_filter, mem_univ, true_and] at ha
        by_cases h : E.debt a < E.resid
        · exact E.debt_mono.monotone (hmin a ⟨h, ha⟩)
        · exact hi.1.le.trans (not_lt.1 h)
    have hbef : E.before j = univ.filter (fun k => i ∈ E.accept k) := by
      rw [E.before_buyback hj]
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_accept]
      constructor
      · intro h; exact Or.inr ⟨h.1, hmin k h⟩
      · rintro (h | h)
        · exact absurd (h.1.trans (E.debt_mono.monotone h.2)) (not_le.2 hi.1)
        · exact ⟨h.1, hi.2.trans_le h.2⟩
    have := ih i hi.2 hi.1
    unfold quantity at this
    rw [hbef, this, hinc, hfold]; ring
  · rw [not_nonempty_iff_eq_empty] at hne
    have hfold : (univ.filter (fun i => j < i)).fold min E.resid E.debt = E.resid := by
      apply le_antisymm
      · rw [fold_min_le]; exact Or.inl le_rfl
      · rw [le_fold_min]
        refine ⟨le_rfl, fun a ha => ?_⟩
        simp only [mem_filter, mem_univ, true_and] at ha
        by_contra h
        have : a ∈ E.before j := by
          rw [E.before_buyback hj]; simp [ha, not_le.1 h]
        rw [hne] at this; simp at this
    rw [hne, sum_empty, hinc, hfold]; ring

/-- **Market clearing.** The executed increments add up to the change of debt
`b' - (1 - lam) b0`, for issuance and for buybacks. -/
theorem market_clears (j : ι) : E.quantity j = E.debt j - (1 - E.lam) * E.b0 := by
  rcases le_or_gt E.resid (E.debt j) with h | h
  · exact E.quantity_issue j h
  · exact E.quantity_buyback j h

lemma inc_nonneg {k : ι} (h : E.resid ≤ E.debt k) : 0 ≤ E.inc k := by
  unfold inc
  rw [ite_eq_left h, sub_nonneg, fold_max_le]
  refine ⟨h, fun a ha => ?_⟩
  simp only [mem_filter, mem_univ, true_and] at ha
  exact (E.debt_mono ha).le

lemma inc_neg {k : ι} (h : E.debt k < E.resid) : E.inc k < 0 := by
  unfold inc
  rw [ite_eq_right (not_le.2 h), sub_neg, lt_fold_min]
  refine ⟨h, fun a ha => ?_⟩
  simp only [mem_filter, mem_univ, true_and] at ha
  exact E.debt_mono ha

/-- The size of the auction is at most the length of any interval that contains the debt grid and
the residual debt. -/
theorem size_le {a b : ℝ} (hd : ∀ j, a ≤ E.debt j ∧ E.debt j ≤ b)
    (hr : a ≤ (1 - E.lam) * E.b0 ∧ (1 - E.lam) * E.b0 ≤ b) : E.size ≤ b - a := by
  change a ≤ E.resid ∧ E.resid ≤ b at hr
  unfold size
  rw [← sum_filter_add_sum_filter_not univ (fun k => E.resid ≤ E.debt k)]
  have h1 : ∑ k ∈ univ.filter (fun k => E.resid ≤ E.debt k), |E.inc k| ≤ b - E.resid := by
    by_cases hne : (univ.filter (fun k => E.resid ≤ E.debt k)).Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image _ id hne
      simp only [mem_filter, mem_univ, true_and, id] at hi hmax
      have h2 : ∑ k ∈ univ.filter (fun k => E.resid ≤ E.debt k), |E.inc k| = E.quantity i := by
        unfold quantity
        refine (sum_congr ?_ fun k hk => ?_)
        · ext k
          simp only [mem_filter, mem_univ, true_and, mem_accept]
          constructor
          · intro h; exact Or.inl ⟨h, hmax k h⟩
          · rintro (h | h)
            · exact h.1
            · exact absurd (hi.trans (E.debt_mono.monotone h.2)) (not_le.2 h.1)
        · simp only [mem_filter, mem_univ, true_and, mem_accept] at hk
          rcases hk with h | h
          · exact abs_of_nonneg (E.inc_nonneg h.1)
          · exact absurd (hi.trans (E.debt_mono.monotone h.2)) (not_le.2 h.1)
      rw [h2, E.quantity_issue i hi]
      linarith [(hd i).2]
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty]; linarith
  have h1' : ∑ k ∈ univ.filter (fun k => ¬ E.resid ≤ E.debt k), |E.inc k| ≤ E.resid - a := by
    by_cases hne : (univ.filter (fun k => ¬ E.resid ≤ E.debt k)).Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image _ id hne
      simp only [mem_filter, mem_univ, true_and, id, not_le] at hi hmin
      have h2 : ∑ k ∈ univ.filter (fun k => ¬ E.resid ≤ E.debt k), |E.inc k| = -E.quantity i := by
        unfold quantity
        rw [← sum_neg_distrib]
        refine (sum_congr ?_ fun k hk => ?_)
        · ext k
          simp only [mem_filter, mem_univ, true_and, mem_accept, not_le]
          constructor
          · intro h; exact Or.inr ⟨h, hmin k h⟩
          · rintro (h | h)
            · exact absurd (h.1.trans (E.debt_mono.monotone h.2)) (not_le.2 hi)
            · exact h.1
        · simp only [mem_filter, mem_univ, true_and, mem_accept] at hk
          rcases hk with h | h
          · exact absurd (h.1.trans (E.debt_mono.monotone h.2)) (not_le.2 hi)
          · exact abs_of_neg (E.inc_neg h.1)
      rw [h2, E.quantity_buyback i hi]
      linarith [(hd i).1]
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty]; linarith
  linarith

end Economy

end OR01
