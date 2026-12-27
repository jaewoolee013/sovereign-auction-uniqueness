import OR02GridTools
import OR02GumbelMean

/-!
# Exact log-sum formula and its dependence on menu size

The shock distribution is OR02.gumbel at each point, with independent coordinates.
No normalization by the cardinality of the menu is made.
-/
open MeasureTheory Finset OR01 OR02 Filter Topology
open scoped ENNReal
namespace OR03.Raw
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ℝ}

def gmean (κ : ℝ) : ℝ := ∫ t, t ∂gumbel κ

lemma formula_cdf (hκ : 0 < κ) (a : ℝ) :
    gumbel κ (Set.Iic a) = ENNReal.ofReal (Real.exp (-Real.exp (-(κ*a)))) := by
  unfold gumbel
  rw [Measure.map_apply (measurable_gumbelMap κ) measurableSet_Iic,
    ← exp_tail (Real.exp_pos (-(κ*a))).le]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [exp_pos_ae] with z hz
  change (-Real.log z / κ ≤ a) ↔ Real.exp (-(κ*a)) ≤ z
  rw [div_le_iff₀ hκ, ← Real.exp_log hz, Real.log_exp, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

def best (v ε : ι → ℝ) : ℝ := univ.sup' univ_nonempty (fun i => v i + ε i)

lemma best_measurable (v : ι → ℝ) : Measurable (best v) := by
  have h := Finset.measurable_sup' (univ_nonempty (α := ι)) (f := fun (j : ι) (ε : ι → ℝ) => v j + ε j)
    fun j _ => by fun_prop
  convert h using 1
  funext ε
  exact (Finset.sup'_apply univ_nonempty (fun (j : ι) (ε : ι → ℝ) => v j + ε j) ε).symm

lemma best_law (hκ : 0 < κ) (v : ι → ℝ) :
    (Measure.pi fun _ : ι => gumbel κ).map (best v) =
      (gumbel κ).map (fun z => z + Real.log (∑ i, Real.exp (κ * v i)) / κ) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (best_measurable v) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  let A := ∑ i, Real.exp (κ * v i)
  have hA : 0 < A := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have e1 : (best v) ⁻¹' (Set.Iic t) = Set.univ.pi (fun i => Set.Iic (t - v i)) := by
    ext ε
    simp only [Set.mem_preimage, Set.mem_Iic, best, sup'_le_iff, mem_univ, true_implies,
      Set.mem_pi, Set.mem_univ]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  have e2 : (fun z => z + Real.log A / κ) ⁻¹' (Set.Iic t) = Set.Iic (t - Real.log A / κ) := by
    ext z
    change (z + Real.log A / κ ≤ t) ↔ z ≤ t - Real.log A / κ
    rw [le_sub_iff_add_le]
  rw [e1, Measure.pi_pi, e2, formula_cdf hκ]
  simp_rw [formula_cdf hκ]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    sum_neg_distrib]
  have hid : -(κ * (t - Real.log A / κ)) = -(κ * t) + Real.log A := by
    field_simp
    ring
  rw [hid, Real.exp_add, Real.exp_log hA]
  have hsum : ∑ i, Real.exp (-(κ * (t - v i))) = Real.exp (-(κ*t)) * A := by
    unfold A
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsum]

theorem emax_logsum (hκ : 0 < κ) (v : ι → ℝ) :
    emaxN (Measure.pi fun _ => gumbel κ) v =
      gmean κ + Real.log (∑ i, Real.exp (κ * v i)) / κ := by
  let M := Measure.pi fun _ : ι => gumbel κ
  change (∫ ε, best v ε ∂M) = _
  have e1 : (∫ y : ℝ, y ∂M.map (best v)) = ∫ ε, best v ε ∂M :=
    integral_map (best_measurable v).aemeasurable (by fun_prop)
  rw [← e1]
  unfold M
  rw [best_law hκ v, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_add (integrable_gumbel κ) (integrable_const _)]
  simp [gmean]

lemma emax_constant (hκ : 0 < κ) (c : ℝ) :
    emaxN (Measure.pi fun _ : ι => gumbel κ) (fun _ => c) =
      gmean κ + Real.log (Fintype.card ι) / κ + c := by
  rw [emax_logsum hκ, sum_const, card_univ, nsmul_eq_mul, Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- A single threshold works for every finite menu with at least that many points. -/
lemma cardinal_threshold (hκ : 0 < κ) (K : ℝ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → K < gmean κ + Real.log (m : ℝ) / κ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((K - gmean κ) * κ))
  refine ⟨N, fun m hm => ?_⟩
  have h : Real.exp ((K - gmean κ) * κ) < (m : ℝ) :=
    hN.trans_le (by exact_mod_cast hm)
  have he := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at he
  linarith [(lt_div_iff₀ hκ).2 he]

end
end OR03.Raw
