import OR03Post
import OR03TimingStrict

/-! The winning issue choice conditional on repayment under the actual i.i.d. Gumbel law. -/
open MeasureTheory Filter OR01 OR02
open scoped ENNReal
noncomputable section
namespace OR03.Timing

/-- The missing tail of the Laplace integral is a survival factor times its full value. -/
private lemma laplace_tail {A s : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) :
    ∫⁻ z in Set.Ioi s, ENNReal.ofReal (Real.exp (-(z * A))) ∂clock =
      ENNReal.ofReal (Real.exp (-(1 + A) * s) / (1 + A)) := by
  have h : -(1 + A) < 0 := by linarith
  unfold clock
  rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hs),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e : ∀ t, ((fun x => ENNReal.ofReal (Real.exp (-x)))
      * fun t => ENNReal.ofReal (Real.exp (-(t * A)))) t
      = ENNReal.ofReal (Real.exp (-(1 + A) * t)) := by
    intro t
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h s)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi h,
    neg_div_neg_eq]

private lemma laplace_upto {A s : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) :
    (∫⁻ z in Set.Iic s, ENNReal.ofReal (Real.exp (-(z * A))) ∂clock).toReal =
      (1 - Real.exp (-(1 + A) * s)) / (1 + A) := by
  have h := lintegral_add_compl (μ := clock) (fun z => ENNReal.ofReal (Real.exp (-(z * A))))
    (measurableSet_Iic (a := s))
  rw [Set.compl_Iic, laplace_tail hA hs, exp_laplace hA] at h
  have hn : (∫⁻ z in Set.Iic s, ENNReal.ofReal (Real.exp (-(z * A))) ∂clock) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add (le_of_eq h))
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hn ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at he
  rw [sub_div]
  linarith

variable {κ : ℝ}

/-- Condition on the shock of the positive tranche. For shock y, its rival's shock
must lie below c + y - a and repayment requires the threshold d - c. -/
private lemma issue_section (hκ : 0 < κ) (d a c : ℝ) :
    law κ {ε | d < rep a c ε ∧ pick a c ε = 1} =
      ∫⁻ y, (Set.Ici (d - c)).indicator
        (fun y => ENNReal.ofReal (Real.exp (-Real.exp (-κ * (c + y - a))))) y ∂gumbel κ := by
  let E := {w : ℝ × ℝ | d - c ≤ w.2 ∧ w.1 ≤ c + w.2 - a}
  have hm : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_fst (by fun_prop))
  have he : {ε | d < rep a c ε ∧ pick a c ε = 1} =ᵐ[law κ]
      MeasurableEquiv.finTwoArrow ⁻¹' E := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [strict_ae hκ d a c] with ε ht
    change (d < rep a c ε ∧ pick a c ε = 1) ↔
      (d - c ≤ ε 1 ∧ ε 0 ≤ c + ε 1 - a)
    rcases lt_or_gt_of_ne ht.1 with h | h
    · have hn := ht.2
      rw [rep, max_eq_right h.le] at hn
      rw [rep, max_eq_right h.le, pick, ite_eq_left h]
      exact ⟨fun hh => ⟨by linarith [hh.1], by linarith⟩,
        fun hh => ⟨lt_of_le_of_ne (by linarith [hh.1]) hn.symm,rfl⟩⟩
    · rw [pick, ite_eq_right h.not_gt]
      exact ⟨fun hh => absurd hh.2 (by decide),fun hh => absurd hh.2 (by linarith)⟩
  rw [measure_congr he, (measurePreserving_finTwoArrow (gumbel κ)).measure_preimage
    hm.nullMeasurableSet, Measure.prod_apply_symm hm]
  refine lintegral_congr fun y => ?_
  by_cases hy : d - c ≤ y
  · have ef : (fun x => (x,y)) ⁻¹' E = Set.Iic (c + y - a) := by
      ext x
      exact and_iff_right hy
    rw [ef, gumbel_cdf hκ, Set.indicator_of_mem (show y ∈ Set.Ici (d - c) from hy)]
  · have ef : (fun x => (x,y)) ⁻¹' E = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun _ h => hy h.1
    rw [ef, measure_empty, Set.indicator_of_notMem (show y ∉ Set.Ici (d - c) from hy)]

/-- Transform the section to the exponential clock and use its truncated transform. -/
private lemma issue_clock (hκ : 0 < κ) (d a c : ℝ) :
    law κ {ε | d < rep a c ε ∧ pick a c ε = 1} =
      ∫⁻ z in Set.Iic (Real.exp (-κ * (d - c))),
        ENNReal.ofReal (Real.exp (-(z * Real.exp (κ * (a - c))))) ∂clock := by
  rw [issue_section hκ, gumbel, lintegral_map (Measurable.indicator (by fun_prop)
    measurableSet_Ici) (measurable_gumbelMap κ), ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr_ae ?_
  filter_upwards [exp_pos_ae] with z hz
  have hi : -Real.log z / κ ∈ Set.Ici (d - c) ↔ z ∈ Set.Iic (Real.exp (-κ * (d - c))) := by
    rw [Set.mem_Ici, Set.mem_Iic, le_div_iff₀ hκ, ← Real.log_le_log_iff hz (Real.exp_pos _),
      Real.log_exp]
    constructor <;> intro h <;> linarith
  by_cases h : -Real.log z / κ ∈ Set.Ici (d - c)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hi.mp h)]
    have he : -κ * (c + -Real.log z / κ - a) = Real.log z + κ * (a - c) := by
      field_simp
      ring
    rw [he, Real.exp_add, Real.exp_log hz]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hi.mpr h)]

/-- The unconditional chance of an executed issue is repayment probability
times the two-option logit share, at any outside value d. -/
theorem issue_joint (hκ : 0 < κ) (d a c : ℝ) :
    (law κ).real {ε | d < rep a c ε ∧ pick a c ε = 1} =
      prob (law κ) d a c * (Real.exp (κ*c) / (Real.exp (κ*a) + Real.exp (κ*c))) := by
  rw [measureReal_def, issue_clock hκ, laplace_upto (Real.exp_pos _).le (Real.exp_pos _).le,
    prob_eq hκ]
  have he : -(1 + Real.exp (κ * (a - c))) * Real.exp (-κ * (d - c)) =
      -Real.exp (-κ * (d - a)) + -Real.exp (-κ * (d - c)) := by
    rw [neg_mul, add_mul, one_mul, ← Real.exp_add,
      show κ * (a - c) + -κ * (d - c) = -κ * (d - a) by ring]
    ring
  rw [he, mul_sub κ a c, Real.exp_sub]
  field_simp
  ring

theorem issue_given_repayment (hκ : 0 < κ) (d a c : ℝ) :
    (law κ).real {ε | d < rep a c ε ∧ pick a c ε = 1} / prob (law κ) d a c =
      Real.exp (κ*c) / (Real.exp (κ*a) + Real.exp (κ*c)) := by
  rw [issue_joint hκ, mul_div_cancel_left₀ _ (gumbel_prob hκ d a c).1.ne']

/-- Every positive unit in the implemented book has this same conditional
execution probability at every public history. -/
theorem unit_given_repayment (hκ : 0 < κ) {b t : ℝ} {u : ℝ → ℝ} {D : I → ℝ} {V Q : Val}
    (H : Post (law κ) b u t D V Q) (s i : I) {x : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    (law κ).real {ε | ε ∈ opening b t u D V s i ∧ x ≤ (policy b t u V s i ε).sold ()} /
      Q s i = Real.exp (κ * v1 b u t V i) /
        (Real.exp (κ * v0 b u V i) + Real.exp (κ * v1 b u t V i)) := by
  simp only [H.lender, policy, sold_iff hx hxb]
  exact issue_given_repayment hκ _ _ _

end OR03.Timing
