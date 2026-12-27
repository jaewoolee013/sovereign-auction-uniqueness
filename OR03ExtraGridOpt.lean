import OR03ExtraGridPrice

/-! Optimality, exact cell probabilities and expected maximum. -/

open MeasureTheory Finset OR01 OR02
namespace OR03.Full.Extra
noncomputable section

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {c : ℝ} (hc : c ∈ Set.Icc (7/2 : ℝ) 5) (s : Fin 2) (i : Fin (n+2))

def val (B : Fin (n+2) → ℝ) (hB : StrictMono B) (c : ℝ) (s : Fin 2) (i : Fin (n+2)) :=
  (stage B hB (32+c) s i).val id (schedule B c) ()

lemma val_eq (j : Fin (n+2)) : val B hB c s i j =
    20 - B i + (stage B hB (32+c) s i).revenue (schedule B c) j +
    1/2 * (32+c - B j + 1/2 * (max (B j - c) 0 + max (B j - (c+4)) 0)) := by
  unfold val Economy.val
  rw [ev_full hB]
  change 20 - 0 - B i + _ + _ = _
  rw [sub_zero]
  rfl

include h0 hT hc in
lemma strict_target {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10)
    {j : Fin (n+2)} (hj : j ≠ idx B x) :
    val B hB c s i j + shockVec B x j <
      val B hB c s i (idx B x) + shockVec B x (idx B x) := by
  let E := stage B hB (32+c) s i
  have hpp := schedule_bounds (w_pos hB h0 hT) c
  have hr := one_rev_mem (E := E) (by rfl) (FiniteDebt.bounds_zero hB h0) hpp
  have hm := monotone_revenue (E := E) (by rfl) (FiniteDebt.bounds_zero hB h0) (fun k => (hpp k).1)
  have hz := idx_le (B := B) h0 hx.1
  have hz0 := FiniteDebt.bounds_zero hB h0 (idx B x)
  rw [val_eq hB, val_eq hB]
  unfold shockVec eps
  rw [ite_eq_left hz]
  rcases lt_or_gt_of_ne hj with hj | hj
  · have hlt := hB hj
    rw [ite_eq_left (hlt.le.trans hz)]
    have ht := hm hj.le
    have hbonus (d : ℝ) : max (B j - d) 0 ≤ max (B (idx B x) - d) 0 :=
      max_le_max (by linarith) le_rfl
    linarith only [ht, hlt, hbonus c, hbonus (c+4)]
  · rw [ite_eq_right (mt ((floor_spec hB h0 hT hx j).mpr) (not_le.mpr hj))]
    have hj0 := FiniteDebt.bounds_zero hB h0 j
    have hj1 := FiniteDebt.bounds_ten hB hT j
    have hbonus (d : ℝ) (hd : 0 ≤ d) : max (B j - d) 0 ≤ 10 :=
      max_le (by linarith) (by norm_num)
    have hc0 : 0 ≤ c := by linarith [hc.1]
    have hr1 : E.revenue (schedule B c) j ≤ B j := (hr j).2
    have hr0 := (hr (idx B x)).1
    linarith only [hj0, hj1, hx.2, hz0, hz, hr1, hr0, hbonus c hc0, hbonus (c+4) (by linarith),
      le_max_right (B (idx B x) - c) (0 : ℝ), le_max_right (B (idx B x) - (c+4)) (0 : ℝ)]

include h0 hT hc in
lemma law_target (a : Unit) (J : (Fin (n+2) → ℝ) → Fin (n+2))
    (hJ : ∀ (ε : Fin (n+2) → ℝ) j, (stage B hB (32+c) s i).val id (schedule B c) a j + ε j ≤
      (stage B hB (32+c) s i).val id (schedule B c) a (J ε) + ε (J ε))
    (hm : ∀ j, MeasurableSet {ε | J ε = j}) (j : Fin (n+2)) :
    (targetLaw B).real {ε | J ε = j} = w B j := by
  rw [w_def, measureReal_def, measureReal_def, targetLaw, Measure.map_apply (meas_vec B) (hm j)]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [supp] with x hx
  change (J (shockVec B x) = j) ↔ idx B x = j
  have hz : J (shockVec B x) = idx B x := by
    by_contra hne
    exact absurd (strict_target hB h0 hT hc s i hx hne) (not_lt.mpr (hJ (shockVec B x) (idx B x)))
  rw [hz]

include h0 hT hc in
lemma max_mean :
    emaxN (targetLaw B) (val B hB c s i) =
      (∑ j, w B j * val B hB c s i j) +
        2 * ((∑ j, w B j * B j) - 15/2) - 33/200 := by
  let v := val B hB c s i
  change (∫ ε, Raw.best v ε ∂ν.map (shockVec B)) = _
  rw [integral_map (meas_vec B).aemeasurable (Raw.best_measurable v).aestronglyMeasurable]
  have he : (fun x => Raw.best v (shockVec B x)) =ᵐ[ν]
      (fun x => v (idx B x) + 2 * (B (idx B x) - x) - 33/200) := by
    filter_upwards [supp] with x hx
    have he : Raw.best v (shockVec B x) = v (idx B x) + shockVec B x (idx B x) := by
      refine le_antisymm (sup'_le _ _ fun j _ => ?_) (best_ge _ _ _)
      by_cases hj : j = idx B x
      · rw [hj]
      · exact (strict_target hB h0 hT hc s i hx hj).le
    rw [he]
    unfold shockVec eps
    rw [ite_eq_left (idx_le (B := B) h0 hx.1)]
    ring
  have h1 := int_idx B v
  have h2 : Integrable (fun x => 2 * (B (idx B x) - x)) ν := ((int_idx B B).sub int_id).const_mul (2 : ℝ)
  have h3 : Integrable (fun x => v (idx B x) + 2 * (B (idx B x) - x)) ν := h1.add h2
  rw [integral_congr_ae he, integral_sub h3 (integrable_const _),
    integral_add h1 h2, integral_const_mul, integral_sub (int_idx B B) int_id,
    mean_id, mean_idx B v, mean_idx B B, integral_const]
  simp [v]

end
end OR03.Full.Extra
