import OR02Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Basic

/-!
# O-R02, logit choice from independent Gumbel shocks

`Measure.pi (gumbel κ)` has no ties and its choice law is `logit κ`. So the logit case of the
theorems is a statement about an actual distribution of preference shocks.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OR02

open OR01

/-- The standard exponential law. -/
noncomputable def clock : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (Real.exp (-x))

/-- The law of `-log(z) / κ` for a standard exponential `z`; its distribution function is
`exp (- exp (-κ t))`. -/
noncomputable def gumbel (κ : ℝ) : Measure ℝ := clock.map fun z => -Real.log z / κ

lemma measurable_gumbelMap (κ : ℝ) : Measurable fun z : ℝ => -Real.log z / κ := by fun_prop

/-- Laplace transform of the exponential law. -/
lemma exp_laplace {A : ℝ} (hA : 0 ≤ A) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(t * A))) ∂clock = ENNReal.ofReal (1 / (1 + A)) := by
  have h1A : -(1 + A) < 0 := by linarith
  unfold clock
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e : ∀ t, ((fun x => ENNReal.ofReal (Real.exp (-x)))
      * fun t => ENNReal.ofReal (Real.exp (-(t * A)))) t
      = ENNReal.ofReal (Real.exp (-(1 + A) * t)) := by
    intro t
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h1A 0)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi h1A]
  congr 1
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Tail of the exponential law. -/
lemma exp_tail {s : ℝ} (hs : 0 ≤ s) : clock {z | s ≤ z} = ENNReal.ofReal (Real.exp (-s)) := by
  have hm : MeasurableSet {z : ℝ | s ≤ z} := measurableSet_Ici
  unfold clock
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm]
  have hset : ({z : ℝ | s ≤ z} ∩ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.Ioi s := by
    refine (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (s : ℝ) : (volume : Measure ℝ) {s} = 0)]
      with z hz
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨h, _⟩; exact lt_of_le_of_ne h (Ne.symm hz)
    · intro h; exact ⟨h.le, hs.trans_lt h⟩
  rw [Measure.restrict_congr_set hset]
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi s) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) s
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi]

instance : IsProbabilityMeasure clock := by
  constructor
  have := exp_laplace le_rfl
  simpa using this

instance (κ : ℝ) : IsProbabilityMeasure (gumbel κ) := by unfold gumbel; infer_instance

lemma exp_noAtoms (a : ℝ) : clock {a} = 0 := by
  unfold clock
  rw [withDensity_apply _ (measurableSet_singleton a),
    Measure.restrict_restrict (measurableSet_singleton a)]
  refine setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left ?_)
  exact measure_singleton a

lemma exp_pos_ae : ∀ᵐ z ∂clock, 0 < z := by
  unfold clock
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- Independent shocks without atoms have no ties, for any finite set of alternatives. -/
lemma noTies_pi {ι : Type*} [Fintype ι] [LinearOrder ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ a, ν {a} = 0) : NoTies (Measure.pi fun _ : ι => ν) := by
  intro i j hij c
  have hind : IndepFun (fun ε : ι → ℝ => ε i) (fun ε => ε j) (Measure.pi fun _ : ι => ν) := by
    have := iIndepFun_pi (μ := fun _ : ι => ν) (X := fun _ x => x) (fun _ => aemeasurable_id)
    exact this.indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 hind
  have hi : (Measure.pi fun _ : ι => ν).map (fun ε => ε i) = ν :=
    (measurePreserving_eval (fun _ : ι => ν) i).map_eq
  have hj : (Measure.pi fun _ : ι => ν).map (fun ε => ε j) = ν :=
    (measurePreserving_eval (fun _ : ι => ν) j).map_eq
  rw [hi, hj] at hmap
  have hms : MeasurableSet {z : ℝ × ℝ | z.1 - z.2 = c} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have : {ε : ι → ℝ | ε i - ε j = c} = (fun ε => (ε i, ε j)) ⁻¹' {z : ℝ × ℝ | z.1 - z.2 = c} := rfl
  rw [this, ← Measure.map_apply (by fun_prop) hms, hmap, Measure.measure_prod_null hms]
  refine Filter.Eventually.of_forall fun t => ?_
  have : Prod.mk t ⁻¹' {z : ℝ × ℝ | z.1 - z.2 = c} = {t - c} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp only [this, hν, Pi.zero_apply]

lemma gumbel_noAtoms {κ : ℝ} (hκ : κ ≠ 0) (a : ℝ) : gumbel κ {a} = 0 := by
  unfold gumbel
  rw [Measure.map_apply (measurable_gumbelMap κ) (measurableSet_singleton a)]
  refine measure_mono_null (t := {Real.exp (-(κ * a))} ∪ {z | ¬ 0 < z}) (fun z hz => ?_) ?_
  · by_cases h : 0 < z
    · left
      have hz' : -Real.log z / κ = a := hz
      rw [div_eq_iff hκ] at hz'
      rw [Set.mem_singleton_iff, ← Real.exp_log h]
      congr 1; linarith
    · exact Or.inr h
  · exact measure_union_null (exp_noAtoms _) (ae_iff.1 exp_pos_ae)

/-- **Logit from Gumbel shocks.** -/
theorem choiceLaw_gumbel {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    choiceLaw (Measure.pi fun _ : Fin (n + 1) => gumbel κ) = logit κ := by
  funext v j
  have hG := measurable_gumbelMap κ
  set η := clock with hη
  set a : Fin n → ℝ := fun k => Real.exp (κ * (v (j.succAbove k) - v j)) with ha
  have ha0 : ∀ k, 0 < a k := fun k => Real.exp_pos _
  -- transport to exponential clocks
  have hpi : (Measure.pi fun _ : Fin (n + 1) => gumbel κ)
      = (Measure.pi fun _ : Fin (n + 1) => η).map fun z i => -Real.log (z i) / κ := by
    unfold gumbel
    exact (Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => η)
      (f := fun _ z => -Real.log z / κ) fun _ => hG.aemeasurable).symm
  have hposae : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) => η), ∀ i, 0 < z i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin (n + 1) => η) i).quasiMeasurePreserving.ae exp_pos_ae
  have hev : (Measure.pi fun _ : Fin (n + 1) => η)
      ((fun z i => -Real.log (z i) / κ) ⁻¹' {ε : Fin (n + 1) → ℝ | ∀ i, v i + ε i ≤ v j + ε j})
      = (Measure.pi fun _ : Fin (n + 1) => η) {z | ∀ k, z j * a k ≤ z (j.succAbove k)} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hposae] with z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have key : ∀ i, v i + -Real.log (z i) / κ ≤ v j + -Real.log (z j) / κ ↔
        z j * Real.exp (κ * (v i - v j)) ≤ z i := by
      intro i
      rw [← Real.log_le_log_iff (mul_pos (hz j) (Real.exp_pos _)) (hz i),
        Real.log_mul (hz j).ne' (Real.exp_pos _).ne', Real.log_exp]
      have e1 : v i + -Real.log (z i) / κ = (κ * v i - Real.log (z i)) / κ := by field_simp; ring
      have e2 : v j + -Real.log (z j) / κ = (κ * v j - Real.log (z j)) / κ := by field_simp; ring
      rw [e1, e2, div_le_div_iff_of_pos_right hκ]
      constructor <;> intro h <;> linarith
    constructor
    · intro h k; exact (key _).1 (h _)
    · intro h i
      rw [key]
      rcases eq_or_ne i j with rfl | hne
      · simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact h k
  have hms : MeasurableSet {w : ℝ × (Fin n → ℝ) | ∀ k, w.1 * a k ≤ w.2 k} := by
    have : {w : ℝ × (Fin n → ℝ) | ∀ k, w.1 * a k ≤ w.2 k} = ⋂ k, {w | w.1 * a k ≤ w.2 k} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) (by fun_prop)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => η) j
  have hset : {z : Fin (n + 1) → ℝ | ∀ k, z j * a k ≤ z (j.succAbove k)}
      = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j) ⁻¹'
        {w : ℝ × (Fin n → ℝ) | ∀ k, w.1 * a k ≤ w.2 k} := by
    ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
  have hA0 : 0 ≤ ∑ k, a k := sum_nonneg fun k _ => (ha0 k).le
  have hprob : (Measure.pi fun _ : Fin (n + 1) => η) {z | ∀ k, z j * a k ≤ z (j.succAbove k)}
      = ENNReal.ofReal (1 / (1 + ∑ k, a k)) := by
    rw [hset, hmp.measure_preimage hms.nullMeasurableSet, Measure.prod_apply hms, ← exp_laplace hA0]
    refine lintegral_congr_ae ?_
    filter_upwards [exp_pos_ae] with t ht
    have : Prod.mk t ⁻¹' {w : ℝ × (Fin n → ℝ) | ∀ k, w.1 * a k ≤ w.2 k}
        = Set.pi Set.univ fun k => {x | t * a k ≤ x} := by
      ext w; simp
    simp only [this]
    rw [Measure.pi_pi]
    have htail : ∀ k, clock {x | t * a k ≤ x} = ENNReal.ofReal (Real.exp (-(t * a k))) :=
      fun k => exp_tail (mul_nonneg ht.le (ha0 k).le)
    simp only [hη, htail]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le, ← Real.exp_sum,
      sum_neg_distrib, mul_sum]
  have hmeas : MeasurableSet {ε : Fin (n + 1) → ℝ | ∀ i, v i + ε i ≤ v j + ε j} :=
    measurableSet_best v j
  unfold choiceLaw
  rw [measureReal_def, hpi, Measure.map_apply (by fun_prop) hmeas, hev, hprob,
    ENNReal.toReal_ofReal (by positivity)]
  unfold logit
  rw [Fin.sum_univ_succAbove _ j]
  have : ∀ k, Real.exp (κ * v (j.succAbove k)) = Real.exp (κ * v j) * a k := fun k => by
    rw [ha, ← Real.exp_add]; congr 1; ring
  simp only [this, ← mul_sum]
  have hp := Real.exp_pos (κ * v j)
  field_simp

lemma gumbel_noTies {κ : ℝ} (hκ : 0 < κ) {ι : Type*} [Fintype ι] [LinearOrder ι] :
    NoTies (Measure.pi fun _ : ι => gumbel κ) := noTies_pi _ (gumbel_noAtoms hκ.ne')

end OR02
