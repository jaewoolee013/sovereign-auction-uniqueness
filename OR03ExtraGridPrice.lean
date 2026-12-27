import OR03ExtraDefs

/-! Two active cutoffs. The quote curve averages payments from both states,
including ranks at which the debt is worthless. All debt levels trade. -/

open MeasureTheory Finset OR01 OR02
namespace OR03.Full.Extra
noncomputable section

variable {n : ℕ}
variable {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {c : ℝ} (s : Fin 2) (i : Fin (n+2))

lemma action_zero (j : Fin (n+2)) :
    action B (32+c) 0 j = true ↔ B j ≤ c+4 := by
  rw [action, decide_eq_true_eq]
  change (28 : ℝ) ≤ 32+c-B j ↔ _
  constructor <;> intro h <;> linarith

lemma action_one (j : Fin (n+2)) :
    action B (32+c) 1 j = true ↔ B j ≤ c := by
  rw [action, decide_eq_true_eq]
  change (32 : ℝ) ≤ 32+c-B j ↔ _
  constructor <;> intro h <;> linarith

lemma ev_full (j : Fin (n+2)) : (stage B hB (32+c) s i).EV j =
    32+c - B j + 1/2 * (max (B j - c) 0 + max (B j - (c+4)) 0) := by
  unfold stage FiniteDebt.economy
  rw [grid_EV]
  simp only [Repeated.cont, value, action_zero, action_one, vd, Matrix.cons_val_zero, Matrix.cons_val_one, max_def]
  split_ifs <;> linarith

lemma eq_full (j : Fin (n+2)) : (stage B hB (32+c) s i).δ * (stage B hB (32+c) s i).EQ j =
    unitPay c (B j) := by
  unfold stage FiniteDebt.economy
  rw [grid_EQ]
  unfold unitPay
  change (4/5) * _ = _
  simp only [gbond, action_zero, action_one]
  split_ifs <;> linarith

lemma eq_antitone : Antitone (stage B hB (32+c) s i).EQ := by
  intro j l hjl
  apply le_of_mul_le_mul_left _ (stage B hB (32+c) s i).δ_pos
  rw [eq_full hB, eq_full hB]
  have := hB.monotone hjl
  unfold unitPay
  split_ifs <;> linarith

def schedule (B : Fin (n+2) → ℝ) (c : ℝ) (j : Fin (n+2)) :=
  bid B c (B j)

variable (hw : ∀ j, 0 < w B j)

include hw in
lemma schedule_bounds (c : ℝ) (k : Fin (n+2)) : 0 ≤ schedule B c k ∧ schedule B c k ≤ 1 := by
  unfold schedule bid
  apply avg_mem (s := univ.filter (fun j => B k ≤ B j)) ⟨k, by simp⟩ _ _ (fun j _ => hw j)
  intro j _
  unfold unitPay
  split_ifs <;> norm_num

include h0 hw in
lemma bids_clear : IsEquilibrium (stage B hB (32+c) s i) (fun _ => w B) id (schedule B c) (fun _ => w B) := by
  let E := stage B hB (32+c) s i
  refine ⟨fun _ _ => rfl, fun k => ?_⟩
  have he : E.accept k = univ.filter (fun j => B k ≤ B j) := by
    rw [accept_issue E (by rw [one_resid (E := E) (by rfl)]; exact FiniteDebt.bounds_zero hB h0 k)]
    simp only [hB.le_iff_le]
  have ha : 0 < ∑ j ∈ E.accept k, w B j :=
    sum_pos (fun j _ => hw j) (E.accept_nonempty k)
  have hp : schedule B c k =
      (∑ j ∈ E.accept k, w B j * (E.δ * E.EQ j)) / (∑ j ∈ E.accept k, w B j) := by
    rw [he]
    simp only [E, eq_full hB]
    rfl
  simp only [univ_unique, sum_singleton]
  change schedule B c k * (1 * ∑ j ∈ E.accept k, w B j) =
     E.δ * (1 * ∑ j ∈ E.accept k, w B j * E.EQ j)
  rw [one_mul, one_mul, hp, div_mul_cancel₀ _ ha.ne', mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

include hT in
lemma bid_txn {q : Quotes (Fin (n+2))} (hq : Quoted (stage B hB (32+c) s i) q (schedule B c))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 10) : q.bid.IsPriceAt t (bid B c t) := by
  let E := stage B hB (32+c) s i
  have hr : E.resid = 0 := one_resid (E := E) (by rfl)
  have hb : t ≤ E.debt (Fin.last (n+1)) - E.resid := by
    rw [hr, sub_zero]
    exact ht'.trans_eq hT.symm
  obtain ⟨k, hk, h1, h2⟩ := unit_in_issue E ht _ hb
  have he : univ.filter (fun j => B k ≤ B j) = univ.filter (fun j => t ≤ B j) := by
    ext j
    have hev := event_issue E hk h1 h2 j
    rw [hr, sub_zero, accept_issue E hk] at hev
    simp only [mem_filter, mem_univ, true_and, hB.le_iff_le] at hev ⊢
    exact hev.symm
  have := (hq k t h1 h2).1 hk
  unfold schedule bid at this
  rw [he] at this
  exact this

include hB hT hw in
lemma bid_top (hc : c ∈ Set.Icc (7/2:ℝ) 5) :
    bid B c 10 = 0 := by
  have he : univ.filter (fun j => 10 ≤ B j) = {Fin.last (n+1)} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hT, hB.le_iff_le]
    exact ⟨fun h => le_antisymm (Fin.le_last j) h, fun h => h.symm.le⟩
  unfold bid avg
  simp only [he, sum_singleton, hT]
  rw [mul_div_cancel_left₀ _ (hw _).ne']
  unfold unitPay
  rw [ite_eq_left (show c < 10 by linarith [hc.2]), ite_eq_left (show c+4 < 10 by linarith [hc.2])]
  norm_num

end
end OR03.Full.Extra
