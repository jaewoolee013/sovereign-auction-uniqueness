import OR03GridGumbel
import OR02SmoothSource

/-!
# Fixed unnormalized Gumbel draws on finer grids

The utility loss from servicing debt has one uniform upper bound. The debt
ceiling, the number of states and the curvature of utility otherwise do not
appear in the cardinality threshold. The expectation of the best shock
dominates this bound. Public and private states need not be independent.
-/
open MeasureTheory Finset OR01 OR02
namespace OR03.Raw
noncomputable section

variable {n : ℕ} {S X L : Type*} [Fintype S] [Fintype X] [Fintype L]
  {R : Repeated (Fin (n+1)) X S} {h : S → ℝ} {u : ℝ → ℝ} {κ K : ℝ}

/-- A uniform primitive upper bound on the one-period advantage of default. -/
structure Regular (R : Repeated (Fin (n+1)) X S) (h : S → ℝ) (u : ℝ → ℝ) (K : ℝ) : Prop where
  one : R.lam = 1
  debt : ∀ j, 0 ≤ R.debt j
  δ1 : R.δ ≤ 1
  β0 : 0 ≤ R.β
  β1 : R.β < 1
  loss : ∀ s x b j r, 0 ≤ r → r ≤ R.debt j →
    u (R.y s - R.g s x) - h s - u (R.y s - R.g s x - R.debt b + r) ≤ K

abbrev iid (κ : ℝ) (n : ℕ) := Measure.pi fun _ : Fin (n+1) => gumbel κ

lemma positive (hκ : 0 < κ) (v : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    0 < choiceLaw (iid κ n) v j := by
  unfold iid
  rw [choiceLaw_gumbel hκ n]
  exact logit_pos _ _ _

variable {VR : S → Fin (n+1) → ℝ} {VD : S → ℝ} {d : S → Fin (n+1) → Bool}
  {Q : S → Fin (n+1) → ℝ} {q : S → Fin (n+1) → Quotes L}
  {o : S → Fin (n+1) → X → (Fin (n+1) → ℝ) → Outcome (Fin (n+1)) L}

lemma q_bounded (H : Regular R h u K) (M : R.Markov h (iid κ n) u VR VD d Q q o)
    (s : S) (b : Fin (n+1)) : 0 ≤ Q s b ∧ Q s b ≤ 1 := by
  rw [M.lender s b, H.one]
  split_ifs <;> simp

lemma stage_bids (H : Regular R h u K) (hκ : 0 < κ)
    {V : S → Fin (n+1) → ℝ} (hQ : ∀ s j, 0 ≤ Q s j ∧ Q s j ≤ 1)
    {s : S} {b : Fin (n+1)} {p : Fin (n+1) → ℝ} {π : X → Fin (n+1) → ℝ}
    (G : IsEquilibrium (R.stage V Q s b) (choiceLaw (iid κ n)) u p π)
    (j : Fin (n+1)) : 0 ≤ p j ∧ p j ≤ 1 := by
  let E := R.stage V Q s b
  rw [congrFun ((E.isEquilibrium_iff (positive hκ) u p π).1 G).1 j]
  apply avg_mem (E.prod_nonempty j) _ _ (fun z _ => E.weight_pos (positive hκ) u p z)
  intro z _
  have hm := mean_mem (R.pr_nonneg s) (R.pr_sum s) (fun s' => hQ s' z.2)
  exact ⟨mul_nonneg R.δ_pos.le hm.1, (mul_le_of_le_one_left hm.1 H.δ1).trans hm.2⟩

/-- Under any candidate continuation at least as good as exclusion, the value
    of repayment strictly exceeds exclusion once the menu is large. -/
lemma strict_stage (H : Regular R h u K) (hκ : 0 < κ)
    (hN : K < gmean κ + Real.log ((n+1 : ℕ) : ℝ) / κ)
    {V : S → Fin (n+1) → ℝ} (hV : ∀ s j, VD s ≤ V s j)
    {s : S} {b : Fin (n+1)} {p : Fin (n+1) → ℝ}
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hD : VD s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s + R.β * ∑ t, R.pr s t * VD t) :
    VD s < ∑ x, R.μ s x * emaxN (iid κ n) ((R.stage V Q s b).val u p x) := by
  let E := R.stage V Q s b
  let C := R.β * ∑ t, R.pr s t * VD t
  let A := fun x => u (R.y s - R.g s x) - h s + C
  have hd : VD s = ∑ x, R.μ s x * A x := by
    unfold A C
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, R.μ_sum, one_mul]
    exact hD
  rw [hd]
  have hx : Nonempty X := E.nonempty_X
  refine sum_lt_sum_of_nonempty univ_nonempty fun x _ =>
    mul_lt_mul_of_pos_left ?_ (R.μ_pos s x)
  have hl : ∀ j, A x - K ≤ E.val u p x j := by
    intro j
    have hr := one_rev_mem (E := E) H.one H.debt hp j
    have hu := H.loss s x b j (E.revenue p j) hr.1 hr.2
    have hc : C ≤ R.β * E.EV j := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) H.β0
      exact mul_le_mul_of_nonneg_left (hV t j) (R.pr_nonneg s t)
    change u (R.y s - R.g s x) - h s + C - K ≤
      u (R.y s - R.g s x - R.debt b + E.revenue p j) + R.β * E.EV j
    linarith
  have hg : emaxN (iid κ n) (fun _ => A x - K) ≤ emaxN (iid κ n) (E.val u p x) :=
    emaxN_mono (integrable_coordinate (integrable_gumbel κ)) hl
  unfold iid at hg
  rw [emax_constant hκ, Fintype.card_fin] at hg
  exact lt_of_lt_of_le (by linarith) hg

theorem strict_repayment (H : Regular R h u K) (hκ : 0 < κ)
    (hN : K < gmean κ + Real.log ((n+1 : ℕ) : ℝ) / κ)
    (M : R.Markov h (iid κ n) u VR VD d Q q o)
    (s : S) (b : Fin (n+1)) :
    VD s < VR s b ∧ d s b = true ∧ Q s b = 1 := by
  have hV : ∀ t j, VD t ≤ Repeated.cont VR VD d t j := by
    intro t j
    unfold Repeated.cont
    split
    · exact (M.decision t j).1 ‹_›
    · exact le_rfl
  obtain ⟨p, G, hp, _⟩ := source_to_grid (gumbel_noTies hκ) (positive hκ) (M.auction s b)
  have hr : VD s < VR s b := by
    rw [M.repay s b]
    simp_rw [source_value (M.auction s b) hp]
    exact strict_stage (Q := Q) (b := b) H hκ hN hV (stage_bids H hκ (q_bounded H M) G) (M.exclusion s)
  have hd : d s b = true := by
    cases he : d s b
    · exact absurd ((M.decision s b).2 he) (not_le.mpr hr)
    · rfl
  refine ⟨hr, hd, ?_⟩
  rw [M.lender, H.one, hd]
  simp

lemma fixed_price (hκ : 0 < κ) {E : Economy (Fin (n+1)) X S} (he : ∀ j, E.EQ j = 1)
    {p : Fin (n+1) → ℝ} {π : X → Fin (n+1) → ℝ}
    (G : IsEquilibrium E (choiceLaw (iid κ n)) u p π) :
    p = fun _ => E.δ := by
  funext j
  rw [congrFun ((E.isEquilibrium_iff (positive hκ) u p π).1 G).1 j]
  unfold Economy.bidMap
  simp only [he, mul_one]
  exact avg_const (E.prod_nonempty j) _ (fun z _ => E.weight_pos (positive hκ) u p z) _

/-- Prices apply to every positive unit in the permitted range, including
    units inside an increment and the endpoint itself. -/
theorem every_price (H : Regular R h u K) (hκ : 0 < κ)
    (hN : K < gmean κ + Real.log ((n+1 : ℕ) : ℝ) / κ)
    (M : R.Markov h (iid κ n) u VR VD d Q q o)
    (s : S) (b j : Fin (n+1)) {t : ℝ} (ht : 0 < t) (hj : t ≤ R.debt j) :
    (q s b).bid.IsPriceAt t R.δ := by
  let E := R.stage (Repeated.cont VR VD d) Q s b
  have he : ∀ j, E.EQ j = 1 := by
    intro j
    change ∑ v, R.pr s v * Q v j = 1
    simp only [fun v => (strict_repayment H hκ hN M v j).2.2, mul_one, R.pr_sum]
  obtain ⟨p, G, hp, _⟩ := source_to_grid (gumbel_noTies hκ) (positive hκ) (M.auction s b)
  obtain ⟨k, h1, h2, hi⟩ := exists_increment (E := E) H.one H.debt ht (j := j) hj
  have hc := (hp k t h1 h2).1 hi
  rw [fixed_price hκ he G] at hc
  exact hc

/-- No parameter in the threshold depends on the grid. -/
theorem eventually_repay (hκ : 0 < κ) (K : ℝ) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n+1 →
      ∀ {R : Repeated (Fin (n+1)) X S} {h : S → ℝ} {u : ℝ → ℝ}, Regular R h u K →
      ∀ {VR VD d Q q} {o : S → Fin (n+1) → X → (Fin (n+1) → ℝ) → Outcome (Fin (n+1)) L},
      R.Markov h (iid κ n) u VR VD d Q q o →
      ∀ s b, VD s < VR s b ∧ d s b = true ∧ Q s b = 1 ∧
        ∀ j t, 0 < t → t ≤ R.debt j → (q s b).bid.IsPriceAt t R.δ := by
  obtain ⟨N, hN⟩ := cardinal_threshold hκ K
  refine ⟨N, ?_⟩
  intro n hn R h u H VR VD d Q q o M s b
  obtain ⟨hv, hd, hq⟩ := strict_repayment H hκ (hN _ hn) M s b
  exact ⟨hv, hd, hq, fun j _ ht hj => every_price H hκ (hN _ hn) M s b j ht hj⟩

end
end OR03.Raw
