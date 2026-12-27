import OR03FloorDefs

/-! From one fixed measure to the weights and expectations of every finite menu. -/
open Finset MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace OR03.Full

lemma int_iff (f : ℝ → ℝ) : Integrable f ν ↔ IntervalIntegrable f volume 0 10 := by
  rw [ν, integrable_add_measure, integrable_smul_measure (by norm_num) (by finiteness),
    integrable_smul_measure (by norm_num) (by finiteness),
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact and_iff_left (integrable_dirac (by finiteness))

lemma int_expect {f : ℝ → ℝ} (hf : Integrable f ν) :
    (∫ x, f x ∂ν) = expect f := by
  obtain ⟨h1,h2⟩ := integrable_add_measure.mp hf
  rw [ν, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, expect, intervalIntegral.integral_of_le (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  ring

lemma int_id : Integrable (fun x : ℝ => x) ν :=
  (int_iff _).mpr (continuous_id.intervalIntegrable _ _)

lemma mean_id : (∫ x, x ∂ν) = 15/2 := by
  rw [int_expect int_id, expect, integral_id]
  norm_num

variable {n : ℕ}

lemma floor_indicator (B : Fin (n+2) → ℝ) (f : ℝ → ℝ) :
    (fun x => f (z B x)) =
    fun x => ∑ j, Set.indicator {x | idx B x = j} (fun _ => f (B j)) x := by
  classical
  ext x
  rw [sum_eq_single (idx B x)]
  · rw [Set.indicator_of_mem (by simp)]; rfl
  · intro j _ hj
    exact Set.indicator_of_notMem (by simpa using hj.symm) _
  · simp

lemma int_floor (B : Fin (n+2) → ℝ) (f : ℝ → ℝ) :
    Integrable (fun x => f (z B x)) ν := by
  rw [floor_indicator]
  exact integrable_finsetSum _ fun j _ => (integrable_const _).indicator (meas_idx B j)

lemma expect_floor (B : Fin (n+2) → ℝ) (f : ℝ → ℝ) :
    expect (fun x => f (z B x)) = ∑ j, w B j * f (B j) := by
  rw [← int_expect (int_floor B f), floor_indicator,
    integral_finsetSum _ (fun j _ => (integrable_const _).indicator (meas_idx B j))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_indicator (meas_idx B j), setIntegral_const, smul_eq_mul]
  rfl

lemma w_sum (B : Fin (n+2) → ℝ) : ∑ j, w B j = 1 := by
  simpa only [mul_one, expect_normalized] using (expect_floor B (fun _ => 1)).symm

variable {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10)

include hB h0 hT

lemma w_top : w B (Fin.last (n+1)) = 1/2 := by
  have h : w B (Fin.last (n+1)) = ν.real {10} := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [supp] with x hx
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hi
      have he := (floor_spec hB h0 hT hx (Fin.last (n+1))).mp hi.ge
      rw [hT] at he
      exact le_antisymm hx.2 he
    · intro hi
      exact le_antisymm (Fin.le_last _) ((floor_spec hB h0 hT hx _).mpr (by rw [hT, hi]))
  rw [h, measureReal_def, ν, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (by norm_num)),
    measure_singleton, Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton _)]
  norm_num [smul_eq_mul]

lemma w_cell (i : Fin (n+1)) : w B i.castSucc = (B i.succ - B i.castSucc)/20 := by
  have hlo := FiniteDebt.bounds_zero hB h0 i.castSucc
  have hhi := FiniteDebt.bounds_ten hB hT i.succ
  have hlt := hB (Fin.castSucc_lt_succ (i := i))
  have h : w B i.castSucc = ν.real (Set.Ioo (B i.castSucc) (B i.succ)) := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    have hn : ∀ᵐ x ∂ν, x ≠ B i.castSucc := by
      rw [ae_iff, show {x : ℝ | ¬ x ≠ B i.castSucc} = {B i.castSucc} by ext; simp,
        ν, add_apply, smul_apply, smul_apply,
        Measure.restrict_apply (measurableSet_singleton _), Measure.dirac_apply,
        Set.indicator_of_notMem (by simp; linarith)]
      rw [measure_mono_null Set.inter_subset_left (measure_singleton (B i.castSucc) :
        volume {B i.castSucc} = 0)]
      simp
    filter_upwards [supp, hn] with x hx hn'
    simp only [Set.mem_Ioo]
    have h1 := floor_spec hB h0 hT hx i.castSucc
    have h2 := floor_spec hB h0 hT hx i.succ
    constructor
    · intro hi
      refine ⟨lt_of_le_of_ne (h1.mp hi.ge) hn'.symm, lt_of_not_ge fun h' => ?_⟩
      exact not_lt.mpr (h2.mpr h') (hi.symm ▸ Fin.castSucc_lt_succ)
    · intro hi
      have hh : idx B x < i.succ := lt_of_not_ge (mt h2.mp (not_le.mpr hi.2))
      exact le_antisymm (show (idx B x).val ≤ i.val from Nat.le_of_lt_succ hh) (h1.mpr hi.1.le)
  have hsub : Set.Ioo (B i.castSucc) (B i.succ) ⊆ Set.Ioc (0:ℝ) 10 :=
    fun _ h' => ⟨hlo.trans_lt h'.1, h'.2.le.trans hhi⟩
  rw [h, measureReal_def, ν, add_apply, smul_apply, smul_apply, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub, Measure.dirac_apply, Set.indicator_of_notMem
      (show (10:ℝ) ∉ Set.Ioo (B i.castSucc) (B i.succ) from fun h' => not_lt.mpr hhi h'.2),
    smul_zero, add_zero, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
  ring

lemma w_pos (j : Fin (n+2)) : 0 < w B j := by
  by_cases he : j = Fin.last (n+1)
  · rw [he, w_top hB h0 hT]; norm_num
  obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.mpr he
  rw [w_cell hB h0 hT]
  exact div_pos (sub_pos.mpr (hB Fin.castSucc_lt_succ)) (by norm_num)

end OR03.Full
