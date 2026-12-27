import OR03GridSelect
import OR03FloorDefs

/-! All menu points are used. The realized issue stops at the largest debt
not exceeding the continuous target. Investors receive their conditional
discounted payment given each executed unit. -/

open MeasureTheory Finset OR01 OR02
namespace OR03.Full
noncomputable section

variable {n : ℕ}

def shockVec (B : Fin (n+2) → ℝ) (x : ℝ) (j : Fin (n+2)) : ℝ := eps x (B j)
def targetLaw (B : Fin (n+2) → ℝ) := ν.map (shockVec B)

lemma meas_vec (B : Fin (n+2) → ℝ) : Measurable (shockVec B) := by
  apply Measurable.of_eval
  intro j
  unfold shockVec eps
  exact (Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop)
    measurable_const).sub measurable_const

instance vec_prob (B : Fin (n+2) → ℝ) : IsProbabilityMeasure (targetLaw B) :=
  ⟨by rw [targetLaw, Measure.map_apply (meas_vec B) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

def value (B : Fin (n+2) → ℝ) (K : ℝ) (_ : Fin 2) (j : Fin (n+2)) := K - B j
def action (B : Fin (n+2) → ℝ) (K : ℝ) (s : Fin 2) (j : Fin (n+2)) :=
  decide (vd s ≤ K - B j)

def stage (B : Fin (n+2) → ℝ) (hB : StrictMono B) (K : ℝ) (s : Fin 2) (i : Fin (n+2)) :=
  (FiniteDebt.economy B hB).stage (Repeated.cont (value B K) vd (action B K))
    (gbond (action B K)) s i

variable {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {K : ℝ} (hK : 79/2 ≤ K) (s : Fin 2) (i : Fin (n+2))

include hT hK in
lemma ev_full (j : Fin (n+2)) : (stage B hB K s i).EV j =
    K - B j + 1/2 * max (B j - (K - 32)) 0 := by
  unfold stage FiniteDebt.economy
  rw [grid_EV]
  have hj := FiniteDebt.bounds_ten hB hT j
  have h₀ : 28 ≤ K - B j := by linarith
  norm_num [Repeated.cont, value, action, vd, h₀]
  rw [max_def]
  split_ifs <;> linarith

include hT hK in
lemma eq_full (j : Fin (n+2)) : (stage B hB K s i).δ * (stage B hB K s i).EQ j =
    (if K - 32 < B j then 2/5 else 4/5) := by
  unfold stage FiniteDebt.economy
  rw [grid_EQ]
  have hj := FiniteDebt.bounds_ten hB hT j
  have h₀ : 28 ≤ K - B j := by linarith
  norm_num [gbond, action, vd, h₀, Repeated.stage, grid]
  split_ifs <;> linarith

include hT hK in
lemma eq_antitone : Antitone (stage B hB K s i).EQ := by
  intro j l hjl
  apply le_of_mul_le_mul_left _ (stage B hB K s i).δ_pos
  rw [eq_full hB hT hK, eq_full hB hT hK]
  have := hB.monotone hjl
  split_ifs <;> linarith

def schedule (B : Fin (n+2) → ℝ) (K : ℝ) (j : Fin (n+2)) :=
  txn B (w B) K (B j)

variable (hw : ∀ j, 0 < w B j)

include hw in
lemma schedule_bounds (K : ℝ) (k : Fin (n+2)) : 0 ≤ schedule B K k ∧ schedule B K k ≤ 1 := by
  unfold schedule txn
  apply avg_mem (s := univ.filter (fun j => B k ≤ B j)) ⟨k, by simp⟩ _ _ (fun j _ => hw j)
  intro j _
  split_ifs <;> norm_num

include h0 hT hw hK in
lemma bids_clear : IsEquilibrium (stage B hB K s i) (fun _ => w B) id (schedule B K) (fun _ => w B) := by
  let E := stage B hB K s i
  refine ⟨fun _ _ => rfl, fun k => ?_⟩
  have he : E.accept k = univ.filter (fun j => B k ≤ B j) := by
    rw [accept_issue E (by rw [one_resid (E := E) (by rfl)]; exact FiniteDebt.bounds_zero hB h0 k)]
    simp only [hB.le_iff_le]
  have ha : 0 < ∑ j ∈ E.accept k, w B j :=
    sum_pos (fun j _ => hw j) (E.accept_nonempty k)
  have hp : schedule B K k =
      (∑ j ∈ E.accept k, w B j * (E.δ * E.EQ j)) / (∑ j ∈ E.accept k, w B j) := by
    rw [he]
    simp only [E, eq_full hB hT hK]
    rfl
  simp only [univ_unique, sum_singleton]
  change schedule B K k * (1 * ∑ j ∈ E.accept k, w B j) =
     E.δ * (1 * ∑ j ∈ E.accept k, w B j * E.EQ j)
  rw [one_mul, one_mul, hp, div_mul_cancel₀ _ ha.ne', mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

include hT in
lemma bid_txn {q : Quotes (Fin (n+2))} (hq : Quoted (stage B hB K s i) q (schedule B K))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 10) : q.bid.IsPriceAt t (txn B (w B) K t) := by
  let E := stage B hB K s i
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
  unfold schedule txn at this
  rw [he] at this
  exact this

include hB hT hw in
lemma txn_top (K : ℝ) :
    txn B (w B) K 10 = if K - 32 < 10 then 2/5 else 4/5 := by
  have he : univ.filter (fun j => 10 ≤ B j) = {Fin.last (n+1)} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hT, hB.le_iff_le]
    exact ⟨fun h => le_antisymm (Fin.le_last j) h, fun h => h.symm.le⟩
  unfold txn avg
  simp only [he, sum_singleton, hT]
  exact mul_div_cancel_left₀ _ (hw _).ne'

end
end OR03.Full
