import OR03GridFullOpt

/-!
# Full support equilibrium on every grid satisfying the scalar equation

The data entering the Markov predicate are independent of the grid except
for the menu itself and restriction of the fixed private target law. -/
open MeasureTheory Finset OR01 OR02
namespace OR03.Full
noncomputable section

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {K : ℝ} (hK : 79/2 ≤ K) (s : Fin 2) (i : Fin (n+2))

include h0 hT hK in
lemma rev_mean :
    ∑ j, w B j * (stage B hB K s i).revenue (schedule B K) j =
      4/5 * (∑ j, w B j * B j) - 2/5 * (∑ j, w B j * (if K-32 < B j then B j else 0)) := by
  have hg := bids_clear hB h0 hT hK s i (w_pos hB h0 hT)
  rw [sum_revenue (by rfl) (by rfl) hg, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [eq_full hB hT hK]
  change w B j * (_ * B j) = _
  split_ifs <;> ring

include h0 hT hK in
lemma val_mean :
    ∑ j, w B j * val B hB K s i j =
      (20 - B i + K/2) +
        3/10 * (∑ j, w B j * B j) - 2/5 * (∑ j, w B j * (if K-32 < B j then B j else 0)) +
        1/4 * (∑ j, w B j * max (B j - (K-32)) 0) := by
  calc
    _ = ∑ j, ((w B j * (20 - B i + K/2) +
          w B j * (stage B hB K s i).revenue (schedule B K) j) -
          1/2 * (w B j * B j) + 1/4 * (w B j * max (B j - (K-32)) 0)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [val_eq hB hT hK]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, w_sum, one_mul,
        rev_mean hB h0 hT hK, ← mul_sum, ← mul_sum]
      ring

variable (hRoot : Root B (w B) K)

include h0 hT hK hRoot in
lemma stage_value :
    emaxN (targetLaw B) (val B hB K s i) = K - B i := by
  rw [max_mean hB h0 hT hK, val_mean hB h0 hT hK]
  unfold Root at hRoot
  linarith

include h0 hT hK in
lemma stage_solution :
    ∃ (q : Quotes (Fin (n+2))), ∃ o, SourceEquilibrium (stage B hB K s i) (targetLaw B) id q o ∧
      Quoted (stage B hB K s i) q (schedule B K) ∧
      law (targetLaw B) o = (fun _ => w B) := by
  have hg := bids_clear hB h0 hT hK s i (w_pos hB h0 hT)
  exact selected hg (price_order_of_antitone hg (fun _ => w_pos hB h0 hT)
    (eq_antitone hB hT hK s i)) (law_target hB h0 hT hK s i)

include h0 hT hK in
lemma policy_floor {q : Quotes (Fin (n+2))}
    {o : Unit → (Fin (n+2) → ℝ) → Outcome (Fin (n+2)) (Fin (n+2))}
    (he : SourceEquilibrium (stage B hB K s i) (targetLaw B) id q o)
    (hq : Quoted (stage B hB K s i) q (schedule B K))
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) :
    (o () (shockVec B x)).debt = idx B x := by
  have hp : ∀ a, Feasible (stage B hB K s i) q a →
      payoff (stage B hB K s i) id q () (shockVec B x) a =
        val B hB K s i a.debt + shockVec B x a.debt := by
    intro a ha
    unfold payoff
    rw [cash_eq_revenue hq ha]
    rfl
  obtain ⟨a, ha, hd⟩ := exists_feasible he.covers_bid he.covers_ask (idx B x)
  have hot := he.optimal () (shockVec B x) a ha
  rw [hp a ha, hp _ (he.clears _ _), hd] at hot
  by_contra hh
  exact (not_lt.mpr hot) (strict_target hB h0 hT hK s i hx hh)

/-- Realized outcomes including the complete bid curve and the purchase event
    for the final unit. At inherited zero debt the auction is always reached. -/
def Implemented (B : Fin (n+2) → ℝ) (hB : StrictMono B) (K : ℝ) : Prop :=
  ∃ (q : Fin 2 → Fin (n+2) → Quotes (Fin (n+2)))
    (o : Fin 2 → Fin (n+2) → Unit → (Fin (n+2) → ℝ) → Outcome (Fin (n+2)) (Fin (n+2))),
    (FiniteDebt.economy B hB).Markov cost (targetLaw B) id (value B K) vd
      (action B K) (gbond (action B K)) q o ∧
    (∀ s, action B K s 0 = true) ∧
    (∀ s i x, x ∈ Set.Icc (0:ℝ) 10 → (o s i () (shockVec B x)).debt = idx B x) ∧
    (∀ s i j, law (targetLaw B) (o s i) () j = w B j ∧ 0 < w B j) ∧
    (∀ s i t, 0 < t → t ≤ 10 → (q s i).bid.IsPriceAt t (txn B (w B) K t)) ∧
    (∀ s, (targetLaw B).real {ε | 10 ≤ B (o s 0 () ε).debt} = 1/2 ∧
      (q s 0).bid.IsPriceAt 10 (if K-32 < 10 then 2/5 else 4/5))

include h0 hT hK hRoot in
theorem markov_full : Implemented B hB K := by
  choose q o he hq ho using stage_solution hB h0 hT hK
  refine ⟨q, o, ⟨he, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i
    rw [univ_unique, sum_singleton]
    change K - B i = 1 * ∫ ε, payoff (stage B hB K s i) id (q s i) () ε (o s i () ε) ∂targetLaw B
    rw [one_mul, source_value (he s i) (hq s i)]
    exact (stage_value hB h0 hT hK s i hRoot).symm
  · intro s
    fin_cases s <;> norm_num [FiniteDebt.economy, grid, vd, cost, Fin.sum_univ_two]
  · intro s i
    simp only [action, value, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun h => h, fun h => (not_le.1 h).le⟩
  · intro s i
    change gbond (action B K) s i =
      if action B K s i then 1 + (1 - (1 : ℝ)) * _ else 0
    simp [gbond]
  · intro s
    simp only [action, h0, sub_zero, decide_eq_true_eq]
    fin_cases s <;> norm_num [vd] <;> linarith
  · exact fun s i _ hx => policy_floor hB h0 hT hK s i (he s i) (hq s i) hx
  · intro s i j
    rw [ho]
    exact ⟨rfl, w_pos hB h0 hT j⟩
  · exact fun s i _ ht ht' => bid_txn hB hT s i (hq s i) ht ht'
  · intro s
    constructor
    · have hh : {ε | 10 ≤ B (o s 0 () ε).debt} =
          {ε | (o s 0 () ε).debt = Fin.last (n+1)} := by
        ext ε
        simp only [Set.mem_ofPred_eq, ← hT, hB.le_iff_le]
        exact ⟨fun h => le_antisymm (Fin.le_last _) h, fun h => h.symm.le⟩
      rw [hh]
      change law (targetLaw B) (o s 0) () (Fin.last (n+1)) = 1/2
      rw [ho]
      exact w_top hB h0 hT
    · rw [← txn_top hB hT (w_pos hB h0 hT)]
      exact bid_txn hB hT s 0 (hq s 0) (by norm_num) le_rfl

end
end OR03.Full
