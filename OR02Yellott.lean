import OR02Levels
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# O-R02, independent shocks that give logit choice among three alternatives

A classical fact on random utility: if independent draws from one law give logit choice
probabilities for three alternatives, then they give logit choice probabilities for every number of
alternatives. The joint law of the two differences determines `φ s * φ t * φ (-s-t)` for the
characteristic function `φ` of the shocks. The characteristic function of the Gumbel law has no
zeros, so the quotient of the two characteristic functions is multiplicative and drops out of the
law of any number of differences.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal

namespace OR02

open OR01

/-- Characteristic function. -/
noncomputable def cf (ν : Measure ℝ) (t : ℝ) : ℂ := ∫ x, cexp ((t * x : ℝ) * I) ∂ν

/-- Differences of the draws `1, …, m` with draw `0`. -/
def gaps (m : ℕ) (ε : Fin (m + 1) → ℝ) (i : Fin m) : ℝ := ε i.succ - ε 0

lemma measurable_gaps (m : ℕ) : Measurable (gaps m) := by unfold gaps; fun_prop

/-- Joint law of the differences. -/
noncomputable def gapLaw (ν : Measure ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  (Measure.pi fun _ : Fin (m + 1) => ν).map (gaps m)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) : IsProbabilityMeasure (gapLaw ν m) :=
  by unfold gapLaw; infer_instance

/-- The choice probabilities depend on the law of the differences only. -/
lemma choiceLaw_gapLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) (v : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) : choiceLaw (Measure.pi fun _ : Fin (m + 1) => ν) v j
      = (gapLaw ν m).real {z | ∀ i, v i + Fin.cons (α := fun _ => ℝ) 0 z i
          ≤ v j + Fin.cons (α := fun _ => ℝ) 0 z j} := by
  have hm : MeasurableSet {z : Fin m → ℝ | ∀ i, v i + Fin.cons (α := fun _ => ℝ) 0 z i
      ≤ v j + Fin.cons (α := fun _ => ℝ) 0 z j} := by
    have h1 : ∀ i : Fin (m + 1), Measurable fun z : Fin m → ℝ => Fin.cons (α := fun _ => ℝ) 0 z i :=
      fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simpa using measurable_pi_apply i
    have : {z : Fin m → ℝ | ∀ i, v i + Fin.cons (α := fun _ => ℝ) 0 z i
        ≤ v j + Fin.cons (α := fun _ => ℝ) 0 z j}
        = ⋂ i, {z | v i + Fin.cons (α := fun _ => ℝ) 0 z i ≤ v j + Fin.cons (α := fun _ => ℝ) 0 z j} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le ((h1 i).const_add _) ((h1 j).const_add _)
  unfold choiceLaw gapLaw
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_gaps m) hm]
  congr 2
  ext ε
  have h2 : ∀ i, Fin.cons (α := fun _ => ℝ) 0 (gaps m ε) i = ε i - ε 0 := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [gaps]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, h2]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> linarith

/-- Characteristic function of the differences. -/
lemma gapLaw_cf (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) (s : Fin m → ℝ) :
    ∫ z, cexp ((∑ i, s i * z i : ℝ) * I) ∂(gapLaw ν m)
      = cf ν (-∑ i, s i) * ∏ i, cf ν (s i) := by
  unfold gapLaw
  rw [integral_map (measurable_gaps m).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h : ∀ ε : Fin (m + 1) → ℝ, cexp ((∑ i, s i * gaps m ε i : ℝ) * I)
      = ∏ i, cexp ((Fin.cons (α := fun _ => ℝ) (-∑ i, s i) s i * ε i : ℝ) * I) := by
    intro ε
    rw [← Complex.exp_sum, ← sum_mul, ← ofReal_sum, Fin.sum_univ_succ]
    congr 3
    simp only [Fin.cons_zero, Fin.cons_succ, gaps]
    rw [neg_mul, sum_mul, ← sub_eq_neg_add, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun i x => cexp ((Fin.cons (α := fun _ => ℝ) (-∑ i, s i) s i * x : ℝ) * I)),
    Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

lemma ext_of_cf {m : ℕ} {P Q : Measure (Fin m → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ s : Fin m → ℝ, ∫ z, cexp ((∑ i, s i * z i : ℝ) * I) ∂P
      = ∫ z, cexp ((∑ i, s i * z i : ℝ) * I) ∂Q) : P = Q := by
  refine Measure.ext_of_charFunDual ?_
  funext L
  rw [charFunDual_apply, charFunDual_apply]
  have hL : ∀ z : Fin m → ℝ, L z = ∑ i, L (Pi.single i 1) * z i := by
    intro z
    have h1 : z = ∑ i, z i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
      funext k
      rw [Finset.sum_apply, sum_eq_single k]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro i _ hik; rw [Pi.smul_apply, Pi.single_eq_of_ne hik.symm, smul_zero]
      · intro h; exact absurd (mem_univ k) h
    conv_lhs => rw [h1]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have e : (fun z => cexp (L z * I)) = fun z => cexp ((∑ i, L (Pi.single i 1) * z i : ℝ) * I) :=
    funext fun z => by rw [hL z]
  rw [e]
  exact h _

lemma cf_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] : cf ν 0 = 1 := by simp [cf]

/-- If two laws give the same law of two differences and the second characteristic function has no
zeros, then the quotient of the characteristic functions is multiplicative. -/
lemma quotient_mul {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h2 : gapLaw ν 2 = gapLaw ν' 2) (h0 : ∀ t, cf ν' t ≠ 0) :
    cf ν 0 / cf ν' 0 = 1 ∧ (∀ s, cf ν (-s) / cf ν' (-s) * (cf ν s / cf ν' s) = 1) ∧
      ∀ s t, cf ν (s + t) / cf ν' (s + t) = cf ν s / cf ν' s * (cf ν t / cf ν' t) := by
  set r : ℝ → ℂ := fun t => cf ν t / cf ν' t with hr
  have r0 : r 0 = 1 := by simp [hr, cf_zero]
  have key : ∀ s t, r (-(s + t)) * (r s * r t) = 1 := by
    intro s t
    have e1 := gapLaw_cf ν 2 ![s, t]
    have e2 := gapLaw_cf ν' 2 ![s, t]
    rw [h2, e2] at e1
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e1
    have a := h0 (-(s + t)); have b := h0 s; have c := h0 t
    simp only [hr]
    rw [← mul_div_mul_comm, ← mul_div_mul_comm, div_eq_one_iff_eq (mul_ne_zero a (mul_ne_zero b c))]
    exact e1.symm
  have inv : ∀ s, r (-s) * r s = 1 := fun s => by
    have := key s 0; rwa [add_zero, r0, mul_one] at this
  refine ⟨r0, inv, fun s t => ?_⟩
  have h3 := inv (s + t); have h4 := key s t
  have h5 : r (-(s + t)) ≠ 0 := left_ne_zero_of_mul_eq_one h3
  exact mul_left_cancel₀ h5 (h3.trans h4.symm)

/-- If two laws give the same law of two differences and one characteristic function has no zeros,
they give the same law of any number of differences. -/
lemma gapLaw_eq {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h2 : gapLaw ν 2 = gapLaw ν' 2) (h0 : ∀ t, cf ν' t ≠ 0) (m : ℕ) : gapLaw ν m = gapLaw ν' m := by
  obtain ⟨r0, inv, hmul⟩ := quotient_mul h2 h0
  set r : ℝ → ℂ := fun t => cf ν t / cf ν' t with hr
  have hcf : ∀ t, cf ν t = r t * cf ν' t := fun t => (div_mul_cancel₀ _ (h0 t)).symm
  have hsum : ∀ s : Fin m → ℝ, r (∑ i, s i) = ∏ i, r (s i) := fun s => by
    induction (univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using r0
    | insert i S hi ih => rw [sum_insert hi, prod_insert hi, ← ih]; exact hmul _ _
  refine ext_of_cf fun s => ?_
  rw [gapLaw_cf, gapLaw_cf]
  simp_rw [hcf]
  rw [prod_mul_distrib, ← hsum]
  have := inv (∑ i, s i)
  linear_combination (cf ν' (-∑ i, s i) * ∏ i, cf ν' (s i)) * this

/-- A continuous multiplicative function on the reals is an exponential function. -/
lemma exp_of_mul {r : ℝ → ℂ} (hc : Continuous r) (h0 : r 0 = 1)
    (hm : ∀ s t, r (s + t) = r s * r t) : ∃ c : ℂ, ∀ t : ℝ, r t = cexp (c * t) := by
  set F : ℝ → ℂ := fun a => ∫ x in (0 : ℝ)..a, r x with hF
  have hd : ∀ a, HasDerivAt F (r a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 :=
    ((hd 0).eventually_ne (c := 0) (by rw [h0]; exact one_ne_zero)).exists
  have hr : ∀ t, r t = (F (t + a) - F t) / F a := by
    intro t
    rw [eq_div_iff ha]
    have h1 : r t * F a = ∫ x in (0 : ℝ)..a, r (t + x) := by
      simp_rw [hm t]; rw [intervalIntegral.integral_const_mul]
    rw [h1, intervalIntegral.integral_comp_add_left (fun x => r x) t, add_zero]
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  set c := (r a - 1) / F a with hcdef
  have hder : ∀ t, HasDerivAt r (c * r t) t := by
    intro t
    have h1 := (((hd (t + a)).comp_add_const t a).sub (hd t)).div_const (F a)
    have h2 : (r (t + a) - r t) / F a = c * r t := by rw [hm, hcdef]; ring
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hr)
  refine ⟨c, fun t => ?_⟩
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => r t * cexp (-c * t)) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => cexp (-c * t)) (cexp (-c * t) * (-c)) t := by
      have h2 : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)
      exact h2.cexp
    refine ((hder t).mul h1).congr_deriv ?_
    ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t 0
  simp only [h0, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h3
  calc r t = r t * cexp (-c * t) * cexp (c * t) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = cexp (c * t) := by rw [h3, one_mul]

lemma cf_eq_charFun (ν : Measure ℝ) (t : ℝ) : cf ν t = charFun ν t := by
  rw [charFun_apply_real]; unfold cf; push_cast; rfl

lemma continuous_cf (ν : Measure ℝ) [IsProbabilityMeasure ν] : Continuous (cf ν) := by
  unfold cf
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun t => Continuous.aestronglyMeasurable (by fun_prop))
    (fun t => Eventually.of_forall fun x => ?_) (integrable_const _)
    (Eventually.of_forall fun x => by fun_prop)
  exact (Complex.norm_exp_ofReal_mul_I _).le

lemma cf_neg (ν : Measure ℝ) (t : ℝ) : cf ν (-t) = (starRingEnd ℂ) (cf ν t) := by
  unfold cf
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- If two laws give the same law of two differences and one characteristic function has no zeros,
then one law is a translate of the other. -/
theorem translate_of_gapLaw {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h2 : gapLaw ν 2 = gapLaw ν' 2) (h0 : ∀ t, cf ν' t ≠ 0) : ∃ m : ℝ, ν = ν'.map (· + m) := by
  obtain ⟨r0, inv, hmul⟩ := quotient_mul h2 h0
  obtain ⟨c, hc⟩ := exp_of_mul (r := fun t => cf ν t / cf ν' t)
    ((continuous_cf ν).div (continuous_cf ν') h0) r0 hmul
  have hre : c.re = 0 := by
    have h1 := inv 1
    have h3 : cf ν (-1) / cf ν' (-1) = (starRingEnd ℂ) (cf ν 1 / cf ν' 1) := by
      rw [cf_neg, cf_neg, map_div₀]
    rw [h3, hc 1, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp] at h1
    have h4 : Real.exp (c * (1 : ℝ)).re ^ 2 = 1 := by exact_mod_cast h1
    have h5 : Real.exp (c * (1 : ℝ)).re = 1 := by
      have := Real.exp_pos (c * (1 : ℝ)).re
      nlinarith
    simpa using h5
  refine ⟨c.im, Measure.ext_of_charFun ?_⟩
  have : IsProbabilityMeasure (ν'.map (· + c.im)) := by infer_instance
  funext t
  rw [← cf_eq_charFun, ← cf_eq_charFun]
  have h3 : cf ν t = cexp (c * t) * cf ν' t := by rw [← hc t, div_mul_cancel₀ _ (h0 t)]
  rw [h3]
  unfold cf
  rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  have h4 : c = c.im * I := by
    apply Complex.ext <;> simp [hre]
  conv_lhs => rw [h4]
  push_cast; ring

/-- The characteristic function of the Gumbel law is a value of the Gamma function. -/
lemma cf_gumbel (κ : ℝ) (t : ℝ) : cf (gumbel κ) t = Complex.Gamma (1 - (t / κ : ℝ) * I) := by
  have hre : 0 < (1 - ((t / κ : ℝ) : ℂ) * I).re := by simp
  unfold cf gumbel
  rw [integral_map (measurable_gumbelMap κ).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), Complex.Gamma_eq_integral hre,
    Complex.GammaIntegral]
  unfold clock
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'), ← Complex.ofReal_log hx0.le]
  congr 2
  push_cast
  ring

lemma cf_gumbel_ne_zero (κ t : ℝ) : cf (gumbel κ) t ≠ 0 := by
  rw [cf_gumbel]
  exact Complex.Gamma_ne_zero_of_re_pos (by simp)

/-- Distribution function of the law of two differences. -/
lemma gapLaw_two_box (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ) :
    (gapLaw ν 2).real (Set.pi Set.univ ![Set.Iic a, Set.Iic b])
      = choiceLaw (Measure.pi fun _ : Fin 3 => ν) ![0, -a, -b] 0 := by
  rw [choiceLaw_gapLaw ν 2]
  congr 1
  ext z
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Set.mem_Iic, add_zero, le_refl, true_and, IsEmpty.forall_iff, and_true]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The choice probabilities for three alternatives determine the law of two differences. -/
lemma gapLaw_two_eq {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : choiceLaw (Measure.pi fun _ : Fin 3 => ν) = choiceLaw (Measure.pi fun _ : Fin 3 => ν')) :
    gapLaw ν 2 = gapLaw ν' 2 := by
  set C : Fin 2 → Set (Set ℝ) := fun _ => Set.range Set.Iic with hC
  have hspan : ∀ i, IsCountablySpanning (C i) := fun _ =>
    ⟨fun n : ℕ => Set.Iic (n : ℝ), fun n => ⟨n, rfl⟩, by
      ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]; exact exists_nat_ge x⟩
  have hgen : (MeasurableSpace.pi : MeasurableSpace (Fin 2 → ℝ))
      = MeasurableSpace.generateFrom (Set.pi Set.univ '' Set.pi Set.univ C) := by
    rw [← generateFrom_pi_eq hspan]
    congr 1
    funext i
    exact (borel_eq_generateFrom_Iic ℝ).symm ▸ (BorelSpace.measurable_eq (α := ℝ))
  refine ext_of_generate_finite _ hgen (IsPiSystem.pi fun _ => isPiSystem_Iic) ?_ (by simp)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨a, ha⟩ := hs 0 (Set.mem_univ _)
  obtain ⟨b, hb⟩ := hs 1 (Set.mem_univ _)
  have e : s = ![Set.Iic a, Set.Iic b] := by
    funext i; fin_cases i
    · exact ha.symm
    · exact hb.symm
  have h1 := (gapLaw_two_box ν a b).trans ((congrFun (congrFun h _) _).trans
    (gapLaw_two_box ν' a b).symm)
  rw [e]
  exact (measureReal_eq_measureReal_iff).1 h1

/-- **From three alternatives to any number.** Independent draws from one law that give logit choice
probabilities for three alternatives give logit choice probabilities for every number. -/
theorem logit_of_three {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ : ℝ} (hκ : 0 < κ)
    (h : choiceLaw (Measure.pi fun _ : Fin 3 => ν) = logit κ) (m : ℕ) :
    choiceLaw (Measure.pi fun _ : Fin (m + 1) => ν) = logit κ := by
  have h3 := gapLaw_eq (gapLaw_two_eq (h.trans (choiceLaw_gumbel hκ 2).symm))
    (cf_gumbel_ne_zero κ) m
  rw [← choiceLaw_gumbel hκ m]
  funext v j
  rw [choiceLaw_gapLaw, choiceLaw_gapLaw, h3]

/-- **The shocks themselves.** Independent draws from one law give logit choice probabilities with
parameter `κ` among three alternatives exactly when the law is a translate of the Gumbel law of
parameter `κ`. -/
theorem three_logit_iff_gumbel {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ : ℝ} (hκ : 0 < κ) :
    choiceLaw (Measure.pi fun _ : Fin 3 => ν) = logit κ ↔ ∃ m : ℝ, ν = (gumbel κ).map (· + m) := by
  constructor
  · intro h
    exact translate_of_gapLaw (gapLaw_two_eq (h.trans (choiceLaw_gumbel hκ 2).symm))
      (cf_gumbel_ne_zero κ)
  · rintro ⟨m, rfl⟩
    have hmp : MeasurePreserving (fun (ε : Fin 3 → ℝ) i => ε i + m)
        (Measure.pi fun _ : Fin 3 => gumbel κ)
        (Measure.pi fun _ : Fin 3 => (gumbel κ).map (· + m)) :=
      measurePreserving_pi (fun _ => gumbel κ) (fun _ => (gumbel κ).map (· + m))
        (f := fun _ x => x + m) fun _ => ⟨by fun_prop, rfl⟩
    rw [← choiceLaw_gumbel hκ 2]
    funext v j
    unfold choiceLaw
    rw [measureReal_def, measureReal_def,
      ← hmp.measure_preimage (measurableSet_best v j).nullMeasurableSet]
    congr 2
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine forall_congr' fun i => ?_
    constructor <;> intro h <;> linarith

end OR02
