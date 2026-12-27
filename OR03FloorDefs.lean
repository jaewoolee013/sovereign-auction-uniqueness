import OR03LimitLaw
import OR03Grid

/-! The fixed target distribution and the index of the largest affordable debt. -/

open Finset MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace OR03.Full

def ν : Measure ℝ := (ENNReal.ofReal (1/20)) • volume.restrict (Set.Ioc (0:ℝ) 10)
    + (ENNReal.ofReal (1/2)) • Measure.dirac 10

instance target_prob : IsProbabilityMeasure ν where
  measure_univ := by
    rw [ν, add_apply, smul_apply, smul_apply,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_eq_one]
    norm_num

lemma supp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 10 := by
  rw [ae_iff, ν, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply' measurableSet_Ioc, Measure.dirac_apply]
  have he : {x : ℝ | x ∉ Set.Icc (0:ℝ) 10} ∩ Set.Ioc 0 10 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => h.1 ⟨h.2.1.le,h.2.2⟩
  rw [he, measure_empty, Set.indicator_of_notMem (by norm_num)]
  simp

variable {n : ℕ}

def idx (B : Fin (n+2) → ℝ) (x : ℝ) : Fin (n+2) :=
  univ.sup fun j => if B j ≤ x then j else 0

def z (B : Fin (n+2) → ℝ) (x : ℝ) : ℝ := B (idx B x)
def w (B : Fin (n+2) → ℝ) (j : Fin (n+2)) : ℝ := ν.real {x | idx B x = j}

lemma idx_mono (B : Fin (n+2) → ℝ) : Monotone (idx B) := by
  intro x y hxy
  refine sup_mono_fun ?_
  intro j _
  by_cases h : B j ≤ x
  · rw [ite_eq_left h, ite_eq_left (h.trans hxy)]
  · rw [ite_eq_right h]; exact Fin.zero_le _

lemma idx_measurable (B : Fin (n+2) → ℝ) : Measurable (idx B) := (idx_mono B).measurable

lemma meas_idx (B : Fin (n+2) → ℝ) (j : Fin (n+2)) : MeasurableSet {x | idx B x = j} :=
  measurableSet_eq_fun (idx_measurable B) measurable_const

lemma w_def (B : Fin (n+2) → ℝ) (j : Fin (n+2)) : w B j = ν.real {x | idx B x = j} := rfl

variable {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10)

include hB in
lemma z_mono : Monotone (z B) := hB.monotone.comp (idx_mono B)

include h0 in
lemma idx_le {x : ℝ} (hx : 0 ≤ x) : B (idx B x) ≤ x := by
  obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup univ_nonempty (fun j => if B j ≤ x then j else 0)
  rw [idx, hj]
  split_ifs with h
  · exact h
  · exact h0.le.trans hx

lemma le_idx (B : Fin (n+2) → ℝ) {x : ℝ} {j : Fin (n+2)} (hj : B j ≤ x) : j ≤ idx B x := by
  have h := le_sup (s := univ) (f := fun i => if B i ≤ x then i else 0) (mem_univ j)
  rw [ite_eq_left hj] at h
  exact h

include hB h0 hT in
lemma floor_spec {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) (j : Fin (n+2)) :
    j ≤ idx B x ↔ B j ≤ x := by
  have hx' : x ∈ Set.Icc 0 (B (Fin.last (n+1))) := by rwa [hT]
  exact ⟨fun h => (hB.monotone h).trans (idx_le h0 hx'.1), le_idx B⟩

end OR03.Full
