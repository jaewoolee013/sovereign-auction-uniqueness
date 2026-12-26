import OR02Response
import OR02Interaction
import OR01Checks

/-!
# O-R02, private spending and continuous debt

Income net of spending `y` is private information of the government and has an arbitrary law on a
bounded interval `[yl, yl + Γ]`. Debt is chosen from `[lo, hi]` with a continuous logit whose
normalisation depends on `y`. A bid is accepted with a probability that averages over `y`, so the
investors' posterior about `y` moves with the bids. The equilibrium exists and is unique when
marginal utility varies little on the consumption set.
-/

open MeasureTheory Set Filter Topology

namespace OR02

open OR01 OR01.Auction

/-- An auction whose government has private information about its income net of spending. The field
`Y` of `base` is not used. -/
structure PrivateAuction where
  base : Auction
  mass : 0 < base.μ (Icc base.lo base.hi)
  yl : ℝ
  Γ : ℝ
  hΓ : 0 ≤ Γ
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  supp : ∀ᵐ y ∂law, y ∈ Icc yl (yl + Γ)

namespace PrivateAuction

variable (E : PrivateAuction)

/-- Unnormalised choice weight of final debt `b` for net income `y`. -/
noncomputable def wt (κ : ℝ) (u p : ℝ → ℝ) (y b : ℝ) : ℝ :=
  Real.exp (κ * (u (y + E.base.rev p b) + E.base.W b))

/-- Normalisation of the choice law for net income `y`. -/
noncomputable def Z (κ : ℝ) (u p : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ b in Icc E.base.lo E.base.hi, E.wt κ u p y b ∂E.base.μ

/-- Equilibrium: given net income `y` the final debt has density `wt y / Z y`, and the bid for
every unit earns zero expected profit over `y` and the final debt, conditional on acceptance. -/
def IsEq (κ : ℝ) (u p : ℝ → ℝ) : Prop :=
  E.base.Admissible p ∧ ∀ z ∈ Icc E.base.lo E.base.hi,
    p z * ∫ y, (∫ b in E.base.exec z, E.wt κ u p y b ∂E.base.μ) / E.Z κ u p y ∂E.law =
      ∫ y, (∫ b in E.base.exec z, E.base.q b * E.wt κ u p y b ∂E.base.μ) / E.Z κ u p y ∂E.law

/-- Consumption stays in `C`, whatever admissible bids investors submit. -/
def Consumes (C : Set ℝ) : Prop :=
  ∀ p, E.base.Admissible p → ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ Icc E.base.lo E.base.hi,
    y + E.base.rev p b ∈ C

/-- Density of the final debt averaged over the private information. -/
noncomputable def mix (κ : ℝ) (u p : ℝ → ℝ) (b : ℝ) : ℝ := ∫ y, E.wt κ u p y b / E.Z κ u p y ∂E.law

variable {E} {κ m h : ℝ} {u : ℝ → ℝ} {C : Set ℝ} {p p' : ℝ → ℝ}

lemma continuousOn_u (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p) :
    ContinuousOn (fun w : ℝ × ℝ => u (w.1 + E.base.rev p w.2))
      (Icc E.yl (E.yl + E.Γ) ×ˢ Icc E.base.lo E.base.hi) := by
  refine hu.comp ?_ fun w hw => hC p hp w.1 hw.1 w.2 hw.2
  exact continuousOn_fst.add ((continuousOn_rev hp).comp continuousOn_snd fun w hw => hw.2)

/-- two-sided bounds on the weights -/
lemma wt_bounds (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) : ∃ K, ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ Icc E.base.lo E.base.hi,
      Real.exp (-K) ≤ E.wt κ u p y b ∧ E.wt κ u p y b ≤ Real.exp K := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_u hu hC hp)
  refine ⟨κ * (B + E.base.M), fun y hy b hb => ?_⟩
  have h1 := hB (y, b) ⟨hy, hb⟩
  rw [Real.norm_eq_abs, abs_le] at h1
  have h2 := abs_le.1 (E.base.W_bdd b hb)
  unfold wt
  constructor
  · refine Real.exp_le_exp.2 ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [h1.1, h2.1]) hκ
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [h1.2, h2.2]) hκ)

lemma law_restrict : E.law.restrict (Icc E.yl (E.yl + E.Γ)) = E.law :=
  Measure.restrict_eq_self_of_ae_mem E.supp

lemma joint_meas (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p) :
    AEStronglyMeasurable (fun w : ℝ × ℝ => E.wt κ u p w.1 w.2)
      (E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))) := by
  have := E.base.fin
  have := E.prob
  have h1 : AEMeasurable (fun w : ℝ × ℝ => u (w.1 + E.base.rev p w.2))
      (E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))) := by
    rw [← law_restrict (E := E), Measure.prod_restrict]
    exact (continuousOn_u hu hC hp).aemeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have h2 : Measurable fun w : ℝ × ℝ => E.base.W w.2 := E.base.W_meas.comp measurable_snd
  exact (Real.measurable_exp.comp_aemeasurable
    ((h1.add h2.aemeasurable).const_mul κ)).aestronglyMeasurable

lemma slice_meas (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p) {y : ℝ}
    (hy : y ∈ Icc E.yl (E.yl + E.Γ)) :
    AEStronglyMeasurable (E.wt κ u p y) (E.base.μ.restrict (Icc E.base.lo E.base.hi)) := by
  have h1 : ContinuousOn (fun b => u (y + E.base.rev p b)) (Icc E.base.lo E.base.hi) :=
    hu.comp (continuousOn_const.add (continuousOn_rev hp)) fun b hb => hC p hp y hy b hb
  exact (Real.measurable_exp.comp_aemeasurable (((h1.aemeasurable measurableSet_Icc).add
    E.base.W_meas.aemeasurable).const_mul κ)).aestronglyMeasurable

lemma wt_integrable (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) {y : ℝ} (hy : y ∈ Icc E.yl (E.yl + E.Γ)) :
    IntegrableOn (E.wt κ u p y) (Icc E.base.lo E.base.hi) E.base.μ := by
  have := E.base.fin
  obtain ⟨K, hK⟩ := wt_bounds hκ hu hC hp
  refine Integrable.of_bound (slice_meas hu hC hp hy) (Real.exp K)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ E.wt κ u p y b from (Real.exp_pos _).le)]
  exact (hK y hy b hb).2

/-- mass of the debt interval -/
lemma mass_real : 0 < E.base.μ.real (Icc E.base.lo E.base.hi) := by
  have := E.base.fin
  exact ENNReal.toReal_pos E.mass.ne' (measure_ne_top _ _)

lemma Z_bounds {K : ℝ} (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) (hK : ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ Icc E.base.lo E.base.hi,
      Real.exp (-K) ≤ E.wt κ u p y b ∧ E.wt κ u p y b ≤ Real.exp K) {y : ℝ}
    (hy : y ∈ Icc E.yl (E.yl + E.Γ)) :
    Real.exp (-K) * E.base.μ.real (Icc E.base.lo E.base.hi) ≤ E.Z κ u p y ∧
      E.Z κ u p y ≤ Real.exp K * E.base.μ.real (Icc E.base.lo E.base.hi) := by
  have := E.base.fin
  have hi := wt_integrable hκ hu hC hp hy
  have hc : ∀ c : ℝ, ∫ _ in Icc E.base.lo E.base.hi, c ∂E.base.μ
      = c * E.base.μ.real (Icc E.base.lo E.base.hi) := fun c => by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  unfold Z
  rw [← hc, ← hc]
  exact ⟨setIntegral_mono_on (integrable_const _) hi measurableSet_Icc fun b hb => (hK y hy b hb).1,
    setIntegral_mono_on hi (integrable_const _) measurableSet_Icc fun b hb => (hK y hy b hb).2⟩

lemma Z_pos (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p)
    {y : ℝ} (hy : y ∈ Icc E.yl (E.yl + E.Γ)) : 0 < E.Z κ u p y := by
  obtain ⟨K, hK⟩ := wt_bounds hκ hu hC hp
  exact (mul_pos (Real.exp_pos _) mass_real).trans_le (Z_bounds hκ hu hC hp hK hy).1

lemma Z_meas (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p) :
    AEStronglyMeasurable (E.Z κ u p) E.law := by
  have := E.base.fin
  have := E.prob
  exact (joint_meas (κ := κ) hu hC hp).integral_prod_right'

/-- the posterior density as a function of private information and final debt -/
lemma ratio_facts (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) : ∃ c d, 0 < c ∧ (∀ y ∈ Icc E.yl (E.yl + E.Γ),
      ∀ b ∈ Icc E.base.lo E.base.hi, c ≤ E.wt κ u p y b / E.Z κ u p y ∧
        E.wt κ u p y b / E.Z κ u p y ≤ d) ∧
    AEStronglyMeasurable (fun w : ℝ × ℝ => E.wt κ u p w.1 w.2 / E.Z κ u p w.1)
      (E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))) := by
  have := E.base.fin
  have := E.prob
  obtain ⟨K, hK⟩ := wt_bounds hκ hu hC hp
  have hμ := mass_real (E := E)
  refine ⟨Real.exp (-K) / (Real.exp K * E.base.μ.real (Icc E.base.lo E.base.hi)),
    Real.exp K / (Real.exp (-K) * E.base.μ.real (Icc E.base.lo E.base.hi)), by positivity,
    fun y hy b hb => ?_, ?_⟩
  · have hZ := Z_bounds hκ hu hC hp hK hy
    have hZ0 := Z_pos hκ hu hC hp hy
    have hw := hK y hy b hb
    exact ⟨div_le_div₀ (Real.exp_pos _ |>.le.trans hw.1) hw.1 hZ0 hZ.2,
      div_le_div₀ (Real.exp_pos _).le hw.2 (by positivity) hZ.1⟩
  · exact ((joint_meas hu hC hp).aemeasurable.div
      (Z_meas hu hC hp).comp_fst.aemeasurable).aestronglyMeasurable

lemma supp_prod : ∀ᵐ w ∂(E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))),
    w.1 ∈ Icc E.yl (E.yl + E.Γ) ∧ w.2 ∈ Icc E.base.lo E.base.hi := by
  have := E.base.fin
  have := E.prob
  have h1 : ∀ᵐ w ∂((E.law.prod E.base.μ).restrict
      (Icc E.yl (E.yl + E.Γ) ×ˢ Icc E.base.lo E.base.hi)),
      w ∈ Icc E.yl (E.yl + E.Γ) ×ˢ Icc E.base.lo E.base.hi :=
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  rw [← Measure.prod_restrict, law_restrict] at h1
  exact h1

lemma ratio_integrable (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) :
    Integrable (fun w : ℝ × ℝ => E.wt κ u p w.1 w.2 / E.Z κ u p w.1)
      (E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))) := by
  have := E.base.fin
  have := E.prob
  obtain ⟨c, d, hc, hcd, hm⟩ := ratio_facts hκ hu hC hp
  refine Integrable.of_bound hm d ?_
  filter_upwards [supp_prod (E := E)] with w hw
  have := hcd w.1 hw.1 w.2 hw.2
  rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans this.1)]
  exact this.2

lemma slice_integrable (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) {b : ℝ} (hb : b ∈ Icc E.base.lo E.base.hi) :
    Integrable (fun y => E.wt κ u p y b / E.Z κ u p y) E.law := by
  have := E.prob
  obtain ⟨c, d, hc, hcd, -⟩ := ratio_facts hκ hu hC hp
  have h1 : AEMeasurable (fun y => u (y + E.base.rev p b)) E.law := by
    rw [← law_restrict (E := E)]
    exact (hu.comp (continuousOn_id.add continuousOn_const)
      fun y hy => hC p hp y hy b hb).aemeasurable measurableSet_Icc
  have h2 : AEMeasurable (fun y => E.wt κ u p y b) E.law :=
    Real.measurable_exp.comp_aemeasurable ((h1.add_const _).const_mul κ)
  refine Integrable.of_bound (h2.div (Z_meas hu hC hp).aemeasurable).aestronglyMeasurable d ?_
  filter_upwards [E.supp] with y hy
  have := hcd y hy b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans this.1)]
  exact this.2

lemma mix_integrable (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) :
    IntegrableOn (E.mix κ u p) (Icc E.base.lo E.base.hi) E.base.μ := by
  have := E.base.fin
  have := E.prob
  exact (ratio_integrable hκ hu hC hp).integral_prod_right

/-- the averaged density is bounded away from zero -/
lemma mix_lower (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) : ∃ c, 0 < c ∧ ∀ b ∈ Icc E.base.lo E.base.hi, c ≤ E.mix κ u p b := by
  have := E.prob
  obtain ⟨c, d, hc, hcd, -⟩ := ratio_facts hκ hu hC hp
  refine ⟨c, hc, fun b hb => ?_⟩
  have h1 : ∫ _, c ∂E.law = c := by simp
  rw [← h1]
  refine integral_mono_ae (integrable_const _) (slice_integrable hκ hu hC hp hb) ?_
  filter_upwards [E.supp] with y hy using (hcd y hy b hb).1

/-- Averaging over private information and integrating over accepted final debt commute. -/
lemma swap (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ b ∈ Icc E.base.lo E.base.hi, |f b| ≤ B)
    (z : ℝ) :
    ∫ y, (∫ b in E.base.exec z, f b * E.wt κ u p y b ∂E.base.μ) / E.Z κ u p y ∂E.law
      = ∫ b in E.base.exec z, f b * E.mix κ u p b ∂E.base.μ := by
  have := E.base.fin
  have := E.prob
  have hle : E.law.prod (E.base.μ.restrict (E.base.exec z))
      ≤ E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set _ (exec_sub' z))
  have h1 : Integrable (fun w : ℝ × ℝ => f w.2 * (E.wt κ u p w.1 w.2 / E.Z κ u p w.1))
      (E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))) := by
    refine (ratio_integrable hκ hu hC hp).bdd_mul (c := B)
      (hf.comp measurable_snd).aestronglyMeasurable ?_
    filter_upwards [supp_prod (E := E)] with w hw
    rw [Real.norm_eq_abs]; exact hfB _ hw.2
  have h2 := integral_integral_swap (μ := E.law) (ν := E.base.μ.restrict (E.base.exec z))
    (f := fun y b => f b * (E.wt κ u p y b / E.Z κ u p y)) (h1.mono_measure hle)
  unfold mix
  simp_rw [← integral_const_mul]
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only; ring

lemma q_bound (b : ℝ) (hb : b ∈ Icc E.base.lo E.base.hi) :
    |E.base.q b| ≤ |E.base.l| + |E.base.l + E.base.D| := by
  have := E.base.q_mem b hb
  rw [abs_le]
  constructor
  · linarith [neg_abs_le E.base.l, abs_nonneg (E.base.l + E.base.D), this.1]
  · linarith [le_abs_self (E.base.l + E.base.D), abs_nonneg E.base.l, this.2]

/-- Zero profit in terms of the averaged density. -/
lemma isEq_iff (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) :
    E.IsEq κ u p ↔ ∀ z ∈ Icc E.base.lo E.base.hi,
      p z * ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ
        = ∫ b in E.base.exec z, E.base.q b * E.mix κ u p b ∂E.base.μ := by
  have h1 : ∀ z, ∫ y, (∫ b in E.base.exec z, E.wt κ u p y b ∂E.base.μ) / E.Z κ u p y ∂E.law
      = ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ := fun z => by
    have := swap hκ hu hC hp (f := fun _ => 1) measurable_const (B := 1) (by simp) z
    simpa using this
  have h2 := fun z => swap hκ hu hC hp E.base.q_meas q_bound z
  unfold IsEq
  simp only [h1, h2]
  exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- The normalisations of two income levels react alike, up to curvature. -/
lemma logZ_diff (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) {θ : ℝ → ℝ} {θ0 W : ℝ}
    (hθm : AEStronglyMeasurable θ (E.base.μ.restrict (Icc E.base.lo E.base.hi)))
    (hθ : ∀ b ∈ Icc E.base.lo E.base.hi, θ0 ≤ θ b ∧ θ b ≤ θ0 + W) (hW : 0 ≤ W) {y y' : ℝ}
    (hy : y ∈ Icc E.yl (E.yl + E.Γ)) (hy' : y' ∈ Icc E.yl (E.yl + E.Γ)) :
    |(Real.log (∫ b in Icc E.base.lo E.base.hi, E.wt κ u p y b * Real.exp (θ b) ∂E.base.μ)
        - Real.log (E.Z κ u p y))
      - (Real.log (∫ b in Icc E.base.lo E.base.hi, E.wt κ u p y' b * Real.exp (θ b) ∂E.base.μ)
        - Real.log (E.Z κ u p y'))| ≤ W * (κ * h * E.Γ) / 4 := by
  have hcu := hu.nearLinear.continuousOn hh
  wlog hyy : y' ≤ y generalizing y y'
  · rw [abs_sub_comm]; exact this hy' hy (not_le.1 hyy).le
  have hae : ∀ {P : ℝ → Prop}, (∀ b ∈ Icc E.base.lo E.base.hi, P b) →
      ∀ᵐ b ∂(E.base.μ.restrict (Icc E.base.lo E.base.hi)), P b := fun hP =>
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hP)
  have h1 := interaction_integral (α := κ * (m * (y - y'))) (R := κ * (h * (y - y')))
    (by have := sub_nonneg.2 hyy; positivity) (wt_integrable hκ hcu hC hp hy')
    (wt_integrable hκ hcu hC hp hy) (hae fun b _ => (Real.exp_pos _).le) (Z_pos hκ hcu hC hp hy')
    (Z_pos hκ hcu hC hp hy) hθm (hae hθ) (hae fun b hb => ?_)
  · refine h1.trans ?_
    have h2 : y - y' ≤ E.Γ := by linarith [hy.2, hy'.1]
    have h3 : κ * (h * (y - y')) ≤ κ * h * E.Γ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ hh)
    have := mul_le_mul_of_nonneg_left h3 hW
    linarith
  · have h2 := hu _ (hC p hp y' hy' b hb) _ (hC p hp y hy b hb) (by linarith)
    have e : y + E.base.rev p b - (y' + E.base.rev p b) = y - y' := by ring
    rw [e] at h2
    unfold wt
    rw [← Real.exp_add, ← Real.exp_add]
    constructor
    · refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h2.1 hκ
      linarith
    · refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h2.2 hκ
      linarith

/-- The averaged density reacts to a change of bids by a factor whose logarithm varies, over the
final debt levels at which unit `z` is sold, by at most `κ m` times the bid changes beyond `z` plus
a curvature term. -/
lemma mix_ratio (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) (hp' : E.base.Admissible p') {z : ℝ}
    (hz : z ∈ Icc E.base.lo E.base.hi) (hne : (E.base.exec z).Nonempty) :
    ∃ α, ∀ b ∈ E.base.exec z,
      Real.exp α * E.mix κ u p b ≤ E.mix κ u p' b ∧
      E.mix κ u p' b ≤ Real.exp (α + (κ * m * E.base.beyond (fun t => |p' t - p t|) z
        + κ * (h * (2 + κ * m * E.Γ / 4)) * ∫ t in E.base.lo..E.base.hi, |p' t - p t|))
          * E.mix κ u p b := by
  have := E.prob
  have hcu := hu.nearLinear.continuousOn hh
  set S := ∫ t in E.base.lo..E.base.hi, |p' t - p t| with hS
  set Bz := E.base.beyond (fun t => |p' t - p t|) z with hBz
  set r : ℝ → ℝ := fun b => E.base.rev p' b - E.base.rev p b with hr
  have mlo : E.base.lo ∈ Icc E.base.lo E.base.hi := ⟨le_rfl, E.base.hlo.trans E.base.hhi⟩
  have mhi : E.base.hi ∈ Icc E.base.lo E.base.hi := ⟨E.base.hlo.trans E.base.hhi, le_rfl⟩
  have rS : ∀ b ∈ Icc E.base.lo E.base.hi, ∀ b' ∈ Icc E.base.lo E.base.hi, r b - r b' ≤ S :=
    fun b hb b' hb' => rev_diff hp hp' mlo mhi hb' hb
  have ra : r E.base.a = 0 := by simp [hr, rev]
  have rB : ∀ b ∈ E.base.exec z, ∀ b' ∈ E.base.exec z, r b - r b' ≤ Bz := by
    intro b hb b' hb'
    simp only [hBz, beyond]
    unfold exec at hb hb'
    split_ifs at hb hb' ⊢
    · exact rev_diff hp hp' hz mhi hb' hb
    · exact rev_diff hp hp' mlo hz hb' hb
  have hrc : ContinuousOn r (Icc E.base.lo E.base.hi) :=
    (continuousOn_rev hp').sub (continuousOn_rev hp)
  obtain ⟨b1, hb1, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, mlo⟩ hrc
  obtain ⟨b2, hb2, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, mlo⟩ hrc
  have r1 : ∀ b ∈ Icc E.base.lo E.base.hi, r b1 ≤ r b := fun b hb => hmin hb
  have r2 : ∀ b ∈ Icc E.base.lo E.base.hi, r b ≤ r b2 := fun b hb => hmax hb
  have r10 : r b1 ≤ 0 := by rw [← ra]; exact r1 _ a_mem
  have r20 : 0 ≤ r b2 := by rw [← ra]; exact r2 _ a_mem
  have r12 : r b2 - r b1 ≤ S := rS b2 hb2 b1 hb1
  have hS0 : 0 ≤ S := by linarith
  -- change of log weights at given income
  set ψ : ℝ → ℝ → ℝ := fun y b =>
    κ * (u (y + E.base.rev p' b) - u (y + E.base.rev p b)) with hψ
  set θ : ℝ → ℝ := fun b => κ * (m * r b) with hθ
  have hψθ : ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ Icc E.base.lo E.base.hi,
      κ * (h * r b1) ≤ ψ y b - θ b ∧ ψ y b - θ b ≤ κ * (h * r b2) := by
    intro y hy b hb
    have e : y + E.base.rev p' b - (y + E.base.rev p b) = r b := by simp only [hr]; ring
    have key : h * r b1 ≤ u (y + E.base.rev p' b) - u (y + E.base.rev p b) - m * r b ∧
        u (y + E.base.rev p' b) - u (y + E.base.rev p b) - m * r b ≤ h * r b2 := by
      have k1 := mul_le_mul_of_nonneg_left (r1 b hb) hh
      have k2 := mul_le_mul_of_nonneg_left (r2 b hb) hh
      have k3 := mul_nonpos_of_nonneg_of_nonpos hh r10
      have k4 := mul_nonneg hh r20
      rcases le_total (y + E.base.rev p b) (y + E.base.rev p' b) with hle | hle
      · have := hu _ (hC p hp y hy b hb) _ (hC p' hp' y hy b hb) hle
        rw [e] at this
        constructor <;> linarith [this.1, this.2]
      · have := hu _ (hC p' hp' y hy b hb) _ (hC p hp y hy b hb) hle
        have e' : y + E.base.rev p b - (y + E.base.rev p' b) = -r b := by rw [← e]; ring
        rw [e'] at this
        constructor <;> linarith [this.1, this.2]
    have k1 := mul_le_mul_of_nonneg_left key.1 hκ
    have k2 := mul_le_mul_of_nonneg_left key.2 hκ
    simp only [hψ, hθ]
    constructor <;> linarith
  have hww : ∀ y b, E.wt κ u p' y b = Real.exp (ψ y b) * E.wt κ u p y b := fun y b => by
    unfold wt; rw [← Real.exp_add]; congr 1; simp only [hψ]; ring
  -- change of the normalisation
  set ζ : ℝ → ℝ := fun y => Real.log (E.Z κ u p' y) - Real.log (E.Z κ u p y) with hζ
  have hθc : ContinuousOn θ (Icc E.base.lo E.base.hi) :=
    continuousOn_const.mul (continuousOn_const.mul hrc)
  have hθm : AEStronglyMeasurable θ (E.base.μ.restrict (Icc E.base.lo E.base.hi)) :=
    (hθc.aemeasurable measurableSet_Icc).aestronglyMeasurable
  have hκm : 0 ≤ κ * m := mul_nonneg hκ hm
  have hθr : ∀ b ∈ Icc E.base.lo E.base.hi, κ * (m * r b1) ≤ θ b ∧
      θ b ≤ κ * (m * r b1) + κ * (m * (r b2 - r b1)) := by
    intro b hb
    have k1 := mul_le_mul_of_nonneg_left (r1 b hb) hκm
    have k2 := mul_le_mul_of_nonneg_left (r2 b hb) hκm
    simp only [hθ]; constructor <;> linarith
  have hθB : ∀ᵐ b ∂(E.base.μ.restrict (Icc E.base.lo E.base.hi)),
      |θ b| ≤ |κ * (m * r b1)| + |κ * (m * r b1) + κ * (m * (r b2 - r b1))| := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => ?_)
    have := hθr b hb
    rw [abs_le]; constructor
    · linarith [neg_abs_le (κ * (m * r b1)), abs_nonneg (κ * (m * r b1) + κ * (m * (r b2 - r b1)))]
    · linarith [le_abs_self (κ * (m * r b1) + κ * (m * (r b2 - r b1))), abs_nonneg (κ * (m * r b1))]
  have hζ1 : ∀ y ∈ Icc E.yl (E.yl + E.Γ),
      κ * (h * r b1) ≤ ζ y - (Real.log (∫ b in Icc E.base.lo E.base.hi,
          E.wt κ u p y b * Real.exp (θ b) ∂E.base.μ) - Real.log (E.Z κ u p y)) ∧
      ζ y - (Real.log (∫ b in Icc E.base.lo E.base.hi,
          E.wt κ u p y b * Real.exp (θ b) ∂E.base.μ) - Real.log (E.Z κ u p y))
        ≤ κ * (h * r b2) := by
    intro y hy
    have hi := wt_integrable hκ hcu hC hp hy
    have hw0 : ∀ᵐ b ∂(E.base.μ.restrict (Icc E.base.lo E.base.hi)), 0 ≤ E.wt κ u p y b :=
      Eventually.of_forall fun b => (Real.exp_pos _).le
    have ht := integrable_tilt hi hθm hθB 1
    have hpos := integral_tilt_pos hi hw0 (Z_pos hκ hcu hC hp hy) hθm hθB 1
    simp only [one_mul] at ht hpos
    have := log_integral_mono (δ1 := κ * (h * r b1)) (δ2 := κ * (h * r b2)) ht
      (wt_integrable hκ hcu hC hp' hy) hpos
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => by
        have h1 := hψθ y hy b hb
        have hw : 0 < E.wt κ u p y b := Real.exp_pos _
        have e : E.wt κ u p' y b
            = Real.exp (ψ y b - θ b) * (E.wt κ u p y b * Real.exp (θ b)) := by
          rw [hww, Real.exp_sub]; field_simp
        rw [e]
        exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1.1) (by positivity),
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1.2) (by positivity)⟩))
    simp only [hζ]
    unfold Z at this ⊢
    constructor <;> linarith [this.1, this.2]
  -- oscillation over income and final debt
  set ω := κ * m * Bz + κ * (h * (2 + κ * m * E.Γ / 4)) * S with hω
  have osc : ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ y' ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ E.base.exec z,
      ∀ b' ∈ E.base.exec z, (ψ y b - ζ y) - (ψ y' b' - ζ y') ≤ ω := by
    intro y hy y' hy' b hb b' hb'
    have a1 := (hψθ y hy b (exec_sub hz hb)).2
    have a2 := (hψθ y' hy' b' (exec_sub hz hb')).1
    have a3 := (hζ1 y hy).1
    have a4 := (hζ1 y' hy').2
    have a5 := (abs_le.1 (logZ_diff hκ hh hu hC hp hθm hθr
      (by have := sub_nonneg.2 (r1 b2 hb2); positivity) hy hy')).1
    have a6 : θ b - θ b' ≤ κ * m * Bz := by
      have := mul_le_mul_of_nonneg_left (rB b hb b' hb') hκm
      simp only [hθ]; linarith
    have a7 : κ * (h * r b2) - κ * (h * r b1) ≤ κ * h * S := by
      have := mul_le_mul_of_nonneg_left r12 (mul_nonneg hκ hh); linarith
    have a8 : κ * (m * (r b2 - r b1)) * (κ * h * E.Γ) / 4 ≤ κ * m * S * (κ * h * E.Γ) / 4 := by
      have hG := E.hΓ
      have h1 := mul_le_mul_of_nonneg_left r12 hκm
      have h2 : κ * (m * (r b2 - r b1)) * (κ * h * E.Γ) ≤ κ * m * S * (κ * h * E.Γ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have e : ω = κ * m * Bz + 2 * (κ * h * S) + κ * m * S * (κ * h * E.Γ) / 4 := by
      rw [hω]; ring
    rw [e]
    linarith
  obtain ⟨b0, hb0⟩ := hne
  have hy0 : E.yl ∈ Icc E.yl (E.yl + E.Γ) := ⟨le_rfl, by linarith [E.hΓ]⟩
  set V : Set ℝ := {v | ∃ y ∈ Icc E.yl (E.yl + E.Γ), ∃ b ∈ E.base.exec z, v = ψ y b - ζ y} with hV
  have hVb : BddBelow V := by
    refine ⟨ψ E.yl b0 - ζ E.yl - ω, ?_⟩
    rintro _ ⟨y, hy, b, hb, rfl⟩
    linarith [osc _ hy0 y hy b0 hb0 b hb]
  have hα1 : ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ E.base.exec z, sInf V ≤ ψ y b - ζ y :=
    fun y hy b hb => csInf_le hVb ⟨y, hy, b, hb, rfl⟩
  have hα2 : ∀ y ∈ Icc E.yl (E.yl + E.Γ), ∀ b ∈ E.base.exec z, ψ y b - ζ y ≤ sInf V + ω :=
    fun y hy b hb => by
      have : ψ y b - ζ y - ω ≤ sInf V := le_csInf ⟨_, E.yl, hy0, b0, hb0, rfl⟩ (by
        rintro _ ⟨y', hy', b', hb', rfl⟩; linarith [osc y hy y' hy' b hb b' hb'])
      linarith
  refine ⟨sInf V, fun b hb => ?_⟩
  have hbI := exec_sub hz hb
  have hratio : ∀ y ∈ Icc E.yl (E.yl + E.Γ), E.wt κ u p' y b / E.Z κ u p' y
      = Real.exp (ψ y b - ζ y) * (E.wt κ u p y b / E.Z κ u p y) := by
    intro y hy
    have z1 := Z_pos hκ hcu hC hp hy
    have z2 := Z_pos hκ hcu hC hp' hy
    have e : Real.exp (ζ y) = E.Z κ u p' y / E.Z κ u p y := by
      simp only [hζ]; rw [Real.exp_sub, Real.exp_log z1, Real.exp_log z2]
    rw [hww, Real.exp_sub, e]; field_simp
  have hq0 : ∀ y ∈ Icc E.yl (E.yl + E.Γ), 0 ≤ E.wt κ u p y b / E.Z κ u p y := fun y hy =>
    div_nonneg (Real.exp_pos _).le (Z_pos hκ hcu hC hp hy).le
  have s1 := slice_integrable hκ hcu hC hp hbI
  have s2 := slice_integrable hκ hcu hC hp' hbI
  unfold mix
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono_ae (s1.const_mul _) s2 ?_
    filter_upwards [E.supp] with y hy
    rw [hratio y hy]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hα1 y hy b hb)) (hq0 y hy)
  · refine integral_mono_ae s2 (s1.const_mul _) ?_
    filter_upwards [E.supp] with y hy
    rw [hratio y hy]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hα2 y hy b hb)) (hq0 y hy)

/-- Break-even bids when the bids are `p`; units that are never sold get the bid `l`. -/
noncomputable def respond (E : PrivateAuction) (κ : ℝ) (u p : ℝ → ℝ) (z : ℝ) : ℝ :=
  E.base.l + (∫ b in E.base.exec z, (E.base.q b - E.base.l) * E.mix κ u p b ∂E.base.μ)
    / ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ

lemma excess_integrable (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) :
    IntegrableOn (fun b => (E.base.q b - E.base.l) * E.mix κ u p b) (Icc E.base.lo E.base.hi)
      E.base.μ := by
  refine (mix_integrable hκ hu hC hp).bdd_mul (c := E.base.D)
    (E.base.q_meas.sub_const _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => ?_))
  have := E.base.q_mem b hb
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2, E.base.D_nonneg]

lemma mix_nonneg (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) (b : ℝ) (hb : b ∈ Icc E.base.lo E.base.hi) : 0 ≤ E.mix κ u p b := by
  obtain ⟨c, hc, h⟩ := mix_lower hκ hu hC hp
  exact hc.le.trans (h b hb)

lemma exec_mass_pos (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) {z : ℝ} (hz : 0 < E.base.μ (E.base.exec z)) :
    0 < ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ := by
  have := E.base.fin
  obtain ⟨c, hc, h⟩ := mix_lower hκ hu hC hp
  have h1 : 0 < c * E.base.μ.real (E.base.exec z) :=
    mul_pos hc (ENNReal.toReal_pos hz.ne' (measure_ne_top _ _))
  refine h1.trans_le ?_
  have h2 : ∫ _ in E.base.exec z, c ∂E.base.μ = c * E.base.μ.real (E.base.exec z) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← h2]
  exact setIntegral_mono_on (integrable_const _)
    ((mix_integrable hκ hu hC hp).mono_set (exec_sub' z)) (exec_meas z)
    fun b hb => h b (exec_sub' z hb)

lemma respond_admissible (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) : E.base.Admissible (E.respond κ u p) := by
  have i1 := mix_integrable hκ hu hC hp
  have i2 := excess_integrable hκ hu hC hp
  have w0 := mix_nonneg hκ hu hC hp
  have h0 : ∀ b ∈ Icc E.base.lo E.base.hi, 0 ≤ (E.base.q b - E.base.l) * E.mix κ u p b :=
    fun b hb => mul_nonneg (sub_nonneg.2 (E.base.q_mem b hb).1) (w0 b hb)
  refine ⟨((measurable_tail h0 i2).div (measurable_tail w0 i1)).const_add _, fun z _ => ?_⟩
  have j1 := i1.mono_set (exec_sub' z)
  have j2 := i2.mono_set (exec_sub' z)
  have a1 : 0 ≤ ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ :=
    setIntegral_nonneg (exec_meas z) fun b hb => w0 b (exec_sub' z hb)
  have a2 : 0 ≤ ∫ b in E.base.exec z, (E.base.q b - E.base.l) * E.mix κ u p b ∂E.base.μ :=
    setIntegral_nonneg (exec_meas z) fun b hb => h0 b (exec_sub' z hb)
  have a3 : ∫ b in E.base.exec z, (E.base.q b - E.base.l) * E.mix κ u p b ∂E.base.μ
      ≤ E.base.D * ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on j2 (j1.const_mul _) (exec_meas z) fun b hb => ?_
    exact mul_le_mul_of_nonneg_right (by linarith [(E.base.q_mem b (exec_sub' z hb)).2])
      (w0 b (exec_sub' z hb))
  unfold respond
  constructor
  · linarith [div_nonneg a2 a1]
  · linarith [div_le_of_le_mul₀ a1 E.base.D_nonneg a3]

/-- On units that can be sold the response is the break-even bid. -/
lemma respond_eq (hκ : 0 ≤ κ) (hu : ContinuousOn u C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) {z : ℝ} (hpos : 0 < E.base.μ (E.base.exec z)) :
    E.respond κ u p z * ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ
      = ∫ b in E.base.exec z, E.base.q b * E.mix κ u p b ∂E.base.μ := by
  have hI := exec_mass_pos hκ hu hC hp hpos
  have j1 := (mix_integrable hκ hu hC hp).mono_set (exec_sub' z)
  have j2 := (excess_integrable hκ hu hC hp).mono_set (exec_sub' z)
  have e : ∫ b in E.base.exec z, E.base.q b * E.mix κ u p b ∂E.base.μ
      = ∫ b in E.base.exec z, (E.base.q b - E.base.l) * E.mix κ u p b ∂E.base.μ
        + E.base.l * ∫ b in E.base.exec z, E.mix κ u p b ∂E.base.μ := by
    rw [← integral_const_mul, ← integral_add j2 (j1.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun b => by ring)
  unfold respond
  rw [e]; field_simp; ring

/-- The response of break-even bids satisfies the bounds of `Response`. -/
theorem response (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) : Response E.base (E.respond κ u) (κ * m * E.base.D / 4)
      (κ * (h * (2 + κ * m * E.Γ / 4)) * E.base.D / 4) := by
  have hcu := hu.nearLinear.continuousOn hh
  have hD := E.base.D_nonneg
  have hG := E.hΓ
  refine ⟨by positivity, by positivity, fun p hp => respond_admissible hκ hcu hC hp,
    fun p z hp hz => ?_, fun p p' hp hp' z hz => ?_⟩
  · have : E.base.exec z = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro b hb
      apply hz
      unfold exec at hb
      split_ifs at hb with ha
      · exact ⟨E.base.hlo.trans ha, hb.1.trans hb.2⟩
      · exact ⟨hb.1.trans hb.2, (not_le.1 ha).le.trans E.base.hhi⟩
    unfold respond; rw [this]; simp
  · have b0 : 0 ≤ E.base.beyond (fun t => |p' t - p t|) z := by
      unfold beyond; split_ifs
      · exact intervalIntegral.integral_nonneg hz.2 fun _ _ => abs_nonneg _
      · exact intervalIntegral.integral_nonneg hz.1 fun _ _ => abs_nonneg _
    have b1 : 0 ≤ ∫ t in E.base.lo..E.base.hi, |p' t - p t| :=
      intervalIntegral.integral_nonneg (E.base.hlo.trans E.base.hhi) fun _ _ => abs_nonneg _
    rcases eq_or_ne (E.base.μ (E.base.exec z)) 0 with h0 | h0
    · unfold respond
      rw [Measure.restrict_eq_zero.2 h0]
      simp only [integral_zero_measure, div_zero, sub_self, abs_zero]
      positivity
    · have hpos := pos_iff_ne_zero.2 h0
      obtain ⟨α, hα⟩ := mix_ratio hκ hm hh hu hC hp hp' hz (nonempty_of_measure_ne_zero h0)
      have hae : ∀ {P : ℝ → Prop}, (∀ b ∈ E.base.exec z, P b) →
          ∀ᵐ b ∂(E.base.μ.restrict (E.base.exec z)), P b := fun hP =>
        (ae_restrict_iff' (exec_meas z)).2 (Eventually.of_forall hP)
      have := mean_shift (ν := E.base.μ.restrict (E.base.exec z))
        (q := fun b => E.base.q b - E.base.l) (l := 0) (D := E.base.D) (α := α)
        (by positivity)
        ((mix_integrable hκ hcu hC hp).mono_set (exec_sub' z))
        ((mix_integrable hκ hcu hC hp').mono_set (exec_sub' z))
        ((excess_integrable hκ hcu hC hp).mono_set (exec_sub' z))
        ((excess_integrable hκ hcu hC hp').mono_set (exec_sub' z))
        (exec_mass_pos hκ hcu hC hp hpos) (exec_mass_pos hκ hcu hC hp' hpos)
        (hae fun b hb => mix_nonneg hκ hcu hC hp b (exec_sub' z hb))
        (hae fun b hb => by
          have := E.base.q_mem b (exec_sub' z hb)
          constructor <;> linarith [this.1, this.2])
        (hae hα)
      unfold respond
      rw [add_sub_add_left_eq_sub]
      refine this.trans (le_of_eq ?_)
      ring

/-- The response uses the bids only through revenue. -/
lemma respond_congr (h : ∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p b = E.base.rev p' b) (z : ℝ) :
    E.respond κ u p z = E.respond κ u p' z := by
  have h1 : ∀ y, ∀ b ∈ Icc E.base.lo E.base.hi, E.wt κ u p y b = E.wt κ u p' y b := fun y b hb => by
    unfold wt; rw [h b hb]
  have h2 : ∀ y, E.Z κ u p y = E.Z κ u p' y := fun y =>
    setIntegral_congr_fun measurableSet_Icc (h1 y)
  have h3 : ∀ b ∈ Icc E.base.lo E.base.hi, E.mix κ u p b = E.mix κ u p' b := fun b hb => by
    unfold mix; simp only [h1 _ b hb, h2]
  unfold respond
  rw [setIntegral_congr_fun (exec_meas z) fun b hb => h3 b (exec_sub' z hb),
    setIntegral_congr_fun (g := fun b => (E.base.q b - E.base.l) * E.mix κ u p' b) (exec_meas z)
      fun b hb => by simp only [h3 b (exec_sub' z hb)]]

/-- Every unit strictly inside the debt interval can be sold or bought back. -/
lemma interior_pos {z : ℝ} (hz : z ∈ Ioo E.base.lo E.base.hi) : 0 < E.base.μ (E.base.exec z) := by
  unfold exec
  split_ifs with ha
  · exact E.base.up_pos z ⟨ha, hz.2⟩
  · exact E.base.dn_pos z ⟨hz.1, (not_le.1 ha).le⟩

/-- **Existence and uniqueness with private spending and continuous debt.** Net income has any law
on an interval of length `Γ`, marginal utility lies between `m > 0` and `m + h` on the consumption
set and `h (2 + κ m Γ / 4) (exp (κ m D (hi - lo) / 4) - 1) < m`. Then an equilibrium exists. All
equilibria raise the same revenue at every final debt level, so choice probabilities and the
posterior about private information coincide, and they have the same bid for every unit that is
traded with positive probability. -/
theorem exists_unique (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hsmall : h * (2 + κ * m * E.Γ / 4)
      * (Real.exp (κ * m * E.base.D * (E.base.hi - E.base.lo) / 4) - 1) < m) :
    ∃ p, E.IsEq κ u p ∧ ∀ p', E.IsEq κ u p' →
      (∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p' b = E.base.rev p b) ∧
        ∀ z ∈ Icc E.base.lo E.base.hi, 0 < E.base.μ (E.base.exec z) → p' z = p z := by
  have hcu := hu.nearLinear.continuousOn hh
  have hG := E.hΓ
  have hle := E.base.hlo.trans E.base.hhi
  have H := response hκ hm.le hh hu hC
  obtain ⟨r, ρ, hr, hρ, h1, h2⟩ := exists_rate (h := h * (2 + κ * m * E.Γ / 4)) hκ hm (by positivity)
    E.base.D_nonneg (sub_nonneg.2 hle) hsmall
  obtain ⟨p, hp, hfix⟩ := H.exists_fixed hr hρ h1 h2
  have hpe : E.IsEq κ u p := by
    rw [isEq_iff hκ hcu hC hp]
    intro z hz
    rcases eq_or_ne (E.base.μ (E.base.exec z)) 0 with h0 | h0
    · rw [Measure.restrict_eq_zero.2 h0]; simp
    · rw [← hfix z hz]; exact respond_eq hκ hcu hC hp (pos_iff_ne_zero.2 h0)
  refine ⟨p, hpe, fun p' hp' => ?_⟩
  have hp'a := hp'.1
  -- on units that can be sold the equilibrium bid is the response
  have hsold : ∀ z ∈ Icc E.base.lo E.base.hi, 0 < E.base.μ (E.base.exec z) →
      E.respond κ u p' z = p' z := by
    intro z hz hpos
    have a1 := (isEq_iff hκ hcu hC hp'a).1 hp' z hz
    have a2 := respond_eq hκ hcu hC hp'a hpos
    rw [← a1] at a2
    exact mul_right_cancel₀ (exec_mass_pos hκ hcu hC hp'a hpos).ne' a2
  set p2 := E.respond κ u p' with hp2
  have hp2a : E.base.Admissible p2 := respond_admissible hκ hcu hC hp'a
  have hrev : ∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p' b = E.base.rev p2 b := by
    intro b hb
    unfold rev
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ E.base.lo ∧ t ≠ E.base.hi := by
      have l1 : ∀ᵐ t : ℝ, t ≠ E.base.lo := by simp [ae_iff, measure_singleton]
      have l2 : ∀ᵐ t : ℝ, t ≠ E.base.hi := by simp [ae_iff, measure_singleton]
      filter_upwards [l1, l2] with t t1 t2 using ⟨t1, t2⟩
    filter_upwards [hne] with t ht hmem
    have hI : t ∈ Icc E.base.lo E.base.hi :=
      ordConnected_Icc.uIcc_subset a_mem hb (uIoc_subset_uIcc hmem)
    exact (hsold t hI (interior_pos ⟨lt_of_le_of_ne hI.1 (Ne.symm ht.1),
      lt_of_le_of_ne hI.2 ht.2⟩)).symm
  have hfix2 : ∀ z ∈ Icc E.base.lo E.base.hi, E.respond κ u p2 z = p2 z := fun z _ =>
    (respond_congr hrev z).symm
  have heq := H.unique hr hρ h1 h2 hp hp2a hfix hfix2
  constructor
  · intro b hb
    rw [hrev b hb]
    unfold rev
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact heq t (ordConnected_Icc.uIcc_subset a_mem hb ht)
  · intro z hz hpos
    rw [← hsold z hz hpos]; exact heq z hz

/-- **CRRA utility.** If consumption stays in `[c0, c1]`, `c0 > 0`, at all admissible bids and all
income levels, then for all small `γ ≥ 0` an equilibrium exists and is unique in the sense of
`exists_unique`. The threshold depends on the economy and on `κ`. -/
theorem crra_exists_unique (E : PrivateAuction) {κ c0 c1 : ℝ} (hκ : 0 ≤ κ) (hc0 : 0 < c0)
    (hc : c0 ≤ c1) (hC : E.Consumes (Icc c0 c1)) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃ p, E.IsEq κ (crra γ) p ∧ ∀ p', E.IsEq κ (crra γ) p' →
      (∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p' b = E.base.rev p b) ∧
        ∀ z ∈ Icc E.base.lo E.base.hi, 0 < E.base.μ (E.base.exec z) → p' z = p z := by
  have hc1 : 0 < c1 := hc0.trans_le hc
  have cont : ∀ c : ℝ, 0 < c → ContinuousAt (fun γ : ℝ => c ^ (-γ)) 0 := fun c h =>
    (Real.continuousAt_const_rpow h.ne').comp continuous_neg.continuousAt
  have hF : ContinuousAt (fun γ : ℝ => (c0 ^ (-γ) - c1 ^ (-γ)) * (2 + κ * c1 ^ (-γ) * E.Γ / 4)
      * (Real.exp (κ * c1 ^ (-γ) * E.base.D * (E.base.hi - E.base.lo) / 4) - 1) - c1 ^ (-γ)) 0 := by
    have h0 := cont c0 hc0
    have h1 := cont c1 hc1
    exact (((h0.sub h1).mul (continuousAt_const.add (((continuousAt_const.mul h1).mul
      continuousAt_const).div_const 4))).mul ((Real.continuous_exp.continuousAt.comp
      ((((continuousAt_const.mul h1).mul continuousAt_const).mul continuousAt_const).div_const
        4)).sub continuousAt_const)).sub h1
  have hneg : (fun γ : ℝ => (c0 ^ (-γ) - c1 ^ (-γ)) * (2 + κ * c1 ^ (-γ) * E.Γ / 4)
      * (Real.exp (κ * c1 ^ (-γ) * E.base.D * (E.base.hi - E.base.lo) / 4) - 1) - c1 ^ (-γ)) 0 < 0 := by
    simp
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (gt_mem_nhds hneg))
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  have := h (y := γ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h1)
  refine exists_unique hκ (Real.rpow_pos_of_pos hc1 _) ?_ (crra_slopeRange h0 hc0) hC (by linarith)
  rw [sub_nonneg]
  exact Real.rpow_le_rpow_of_nonpos hc0 hc (by linarith)

end PrivateAuction

end OR02
