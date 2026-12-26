import OR02Private

/-!
# O-R02, private information about spending, continuation values and repayment

The government's type `t` has an arbitrary law. The type determines income net of spending, an
additive term in the continuation value of each debt level, and the value of a unit of debt for
investors. The posterior about the type therefore matters for prices (adverse selection). The
equilibrium exists and is unique when marginal utility varies little and types disagree little about
the *relative* continuation values of debt levels. Private spending alone satisfies the second
condition with zero disagreement.
-/

open MeasureTheory Set Filter Topology

namespace OR02

open OR01 OR01.Auction

/-- A conditional mean of `q ∈ [l, l + D]` moves by at most `D ω / 4` when the weights are multiplied
by a factor between `exp α` and `exp (α + ω)`; version for any measurable space. -/
lemma mean_shift_gen {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {q w w' : Ω → ℝ} {l D ω α : ℝ} (hω : 0 ≤ ω)
    (hw : Integrable w ν) (hw' : Integrable w' ν) (hqw : Integrable (fun b => q b * w b) ν)
    (hqw' : Integrable (fun b => q b * w' b) ν) (hpos : 0 < ∫ b, w b ∂ν) (hpos' : 0 < ∫ b, w' b ∂ν)
    (hw0 : ∀ᵐ b ∂ν, 0 ≤ w b) (hq : ∀ᵐ b ∂ν, l ≤ q b ∧ q b ≤ l + D)
    (h1 : ∀ᵐ b ∂ν, Real.exp α * w b ≤ w' b ∧ w' b ≤ Real.exp (α + ω) * w b) :
    |(∫ b, q b * w' b ∂ν) / (∫ b, w' b ∂ν) - (∫ b, q b * w b ∂ν) / (∫ b, w b ∂ν)| ≤ D * ω / 4 := by
  set I := ∫ b, w b ∂ν with hI
  set I' := ∫ b, w' b ∂ν with hI'
  set J := ∫ b, q b * w b ∂ν with hJ
  set J' := ∫ b, q b * w' b ∂ν with hJ'
  have eP : ∫ b, (q b * w b - l * w b) ∂ν = J - l * I := by
    rw [integral_sub hqw (hw.const_mul l), integral_const_mul]
  have eP' : ∫ b, (q b * w' b - l * w' b) ∂ν = J' - l * I' := by
    rw [integral_sub hqw' (hw'.const_mul l), integral_const_mul]
  have eN : ∫ b, ((l + D) * w b - q b * w b) ∂ν = (l + D) * I - J := by
    rw [integral_sub (hw.const_mul _) hqw, integral_const_mul]
  have eN' : ∫ b, ((l + D) * w' b - q b * w' b) ∂ν = (l + D) * I' - J' := by
    rw [integral_sub (hw'.const_mul _) hqw', integral_const_mul]
  have iP := hqw.sub (hw.const_mul l)
  have iP' := hqw'.sub (hw'.const_mul l)
  have iN := (hw.const_mul (l + D)).sub hqw
  have iN' := (hw'.const_mul (l + D)).sub hqw'
  have hw0' : ∀ᵐ b ∂ν, 0 ≤ w' b := by
    filter_upwards [hw0, h1] with b h2 h3
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h3.1
  have pP : 0 ≤ J - l * I := by
    rw [← eP]; refine integral_nonneg_of_ae ?_
    filter_upwards [hw0, hq] with b h2 h3
    have := mul_nonneg (sub_nonneg.2 h3.1) h2
    simp only [Pi.zero_apply]; linarith
  have pP' : 0 ≤ J' - l * I' := by
    rw [← eP']; refine integral_nonneg_of_ae ?_
    filter_upwards [hw0', hq] with b h2 h3
    have := mul_nonneg (sub_nonneg.2 h3.1) h2
    simp only [Pi.zero_apply]; linarith
  have pN : 0 ≤ (l + D) * I - J := by
    rw [← eN]; refine integral_nonneg_of_ae ?_
    filter_upwards [hw0, hq] with b h2 h3
    have := mul_nonneg (sub_nonneg.2 h3.2) h2
    simp only [Pi.zero_apply]; linarith
  have pN' : 0 ≤ (l + D) * I' - J' := by
    rw [← eN']; refine integral_nonneg_of_ae ?_
    filter_upwards [hw0', hq] with b h2 h3
    have := mul_nonneg (sub_nonneg.2 h3.2) h2
    simp only [Pi.zero_apply]; linarith
  have uP : J' - l * I' ≤ Real.exp (α + ω) * (J - l * I) := by
    rw [← eP, ← eP', ← integral_const_mul]
    refine integral_mono_ae iP' (iP.const_mul _) ?_
    filter_upwards [hq, h1] with b h2 h3
    have := mul_le_mul_of_nonneg_left h3.2 (sub_nonneg.2 h2.1)
    linarith
  have lP : Real.exp α * (J - l * I) ≤ J' - l * I' := by
    rw [← eP, ← eP', ← integral_const_mul]
    refine integral_mono_ae (iP.const_mul _) iP' ?_
    filter_upwards [hq, h1] with b h2 h3
    have := mul_le_mul_of_nonneg_left h3.1 (sub_nonneg.2 h2.1)
    linarith
  have uN : (l + D) * I' - J' ≤ Real.exp (α + ω) * ((l + D) * I - J) := by
    rw [← eN, ← eN', ← integral_const_mul]
    refine integral_mono_ae iN' (iN.const_mul _) ?_
    filter_upwards [hq, h1] with b h2 h3
    have := mul_le_mul_of_nonneg_left h3.2 (sub_nonneg.2 h2.2)
    linarith
  have lN : Real.exp α * ((l + D) * I - J) ≤ (l + D) * I' - J' := by
    rw [← eN, ← eN', ← integral_const_mul]
    refine integral_mono_ae (iN.const_mul _) iN' ?_
    filter_upwards [hq, h1] with b h2 h3
    have := mul_le_mul_of_nonneg_left h3.1 (sub_nonneg.2 h2.2)
    linarith
  set P := J - l * I with hP
  set P' := J' - l * I' with hP'
  set N := (l + D) * I - J with hN
  set N' := (l + D) * I' - J' with hN'
  have sPN : P + N = D * I := by rw [hP, hN]; ring
  have sPN' : P' + N' = D * I' := by rw [hP', hN']; ring
  have hD : 0 ≤ D := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hpos
    linarith
  have hexp := Real.exp_add α ω
  have e1 := (Real.exp_pos α).le
  have e2 := (Real.exp_pos ω).le
  have c1 : P' * N ≤ Real.exp ω * P * N' := by
    calc P' * N ≤ Real.exp (α + ω) * P * N := mul_le_mul_of_nonneg_right uP pN
      _ = Real.exp ω * P * (Real.exp α * N) := by rw [hexp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lN (mul_nonneg e2 pP)
  have c2 : N' * P ≤ Real.exp ω * N * P' := by
    calc N' * P ≤ Real.exp (α + ω) * N * P := mul_le_mul_of_nonneg_right uN pP
      _ = Real.exp ω * N * (Real.exp α * P) := by rw [hexp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lP (mul_nonneg e2 pN)
  rcases hD.eq_or_lt with h0 | hD0
  · have z1 : P + N = 0 := by rw [sPN, ← h0, zero_mul]
    have z2 : P' + N' = 0 := by rw [sPN', ← h0, zero_mul]
    have z3 : J = l * I := by have : P = 0 := by linarith
                              linarith
    have z4 : J' = l * I' := by have : P' = 0 := by linarith
                                linarith
    rw [z3, z4, mul_div_assoc, mul_div_assoc, div_self hpos.ne', div_self hpos'.ne', sub_self,
      abs_zero, ← h0]
    simp
  · have s1 : 0 < P + N := by rw [sPN]; positivity
    have s1' : 0 < P' + N' := by rw [sPN']; positivity
    have t1 := two_point pP pN s1 pP' pN' s1' hω c1
    have t2 := two_point pN pP (by linarith) pN' pP' (by linarith) hω c2
    have r1 : P / (P + N) = (J / I - l) / D := by rw [sPN, hP]; field_simp
    have r1' : P' / (P' + N') = (J' / I' - l) / D := by rw [sPN', hP']; field_simp
    have r2 : N / (N + P) = 1 - (J / I - l) / D := by rw [← r1, add_comm N P]; field_simp; ring
    have r2' : N' / (N' + P') = 1 - (J' / I' - l) / D := by
      rw [← r1', add_comm N' P']; field_simp; ring
    rw [r1, r1'] at t1
    rw [r2, r2'] at t2
    have t3 : (J' / I' - J / I) / D ≤ ω / 4 := by
      rw [show (J' / I' - J / I) / D = (J' / I' - l) / D - (J / I - l) / D by ring]; exact t1
    have t4 : (J / I - J' / I') / D ≤ ω / 4 := by
      rw [show (J / I - J' / I') / D
        = 1 - (J' / I' - l) / D - (1 - (J / I - l) / D) by ring]; exact t2
    rw [div_le_iff₀ hD0] at t3 t4
    rw [abs_le]; constructor <;> linarith

/-- An auction whose government has a private type. The fields `Y`, `q`, `W` of `base` are not used
in the equilibrium conditions. -/
structure TypedAuction (Θ : Type*) [MeasurableSpace Θ] where
  base : Auction
  mass : 0 < base.μ (Icc base.lo base.hi)
  law : Measure Θ
  prob : IsProbabilityMeasure law
  /-- income net of spending and debt service -/
  y : Θ → ℝ
  y_meas : Measurable y
  yl : ℝ
  Γ : ℝ
  y_mem : ∀ t, y t ∈ Icc yl (yl + Γ)
  /-- discounted expected continuation value -/
  W : Θ → ℝ → ℝ
  W_meas : Measurable (Function.uncurry W)
  M : ℝ
  W_bdd : ∀ t, ∀ b ∈ Icc base.lo base.hi, |W t b| ≤ M
  /-- disagreement of types about the relative continuation values of debt levels -/
  Λ : ℝ
  W_osc : ∀ t t', ∀ b ∈ Icc base.lo base.hi, ∀ b' ∈ Icc base.lo base.hi,
    (W t b - W t' b) - (W t b' - W t' b') ≤ Λ
  /-- discounted expected value of a unit of debt -/
  q : Θ → ℝ → ℝ
  q_meas : Measurable (Function.uncurry q)
  q_mem : ∀ t, ∀ b ∈ Icc base.lo base.hi, base.l ≤ q t b ∧ q t b ≤ base.l + base.D

namespace TypedAuction

variable {Θ : Type*} [MeasurableSpace Θ] (E : TypedAuction Θ)

/-- Unnormalised choice weight of final debt `b` for type `t`. -/
noncomputable def wt (κ : ℝ) (u p : ℝ → ℝ) (t : Θ) (b : ℝ) : ℝ :=
  Real.exp (κ * (u (E.y t + E.base.rev p b) + E.W t b))

/-- Normalisation of the choice law of type `t`. -/
noncomputable def Z (κ : ℝ) (u p : ℝ → ℝ) (t : Θ) : ℝ :=
  ∫ b in Icc E.base.lo E.base.hi, E.wt κ u p t b ∂E.base.μ

/-- Probability density of the final debt `b` for type `t`. -/
noncomputable def dens (κ : ℝ) (u p : ℝ → ℝ) (t : Θ) (b : ℝ) : ℝ := E.wt κ u p t b / E.Z κ u p t

/-- Equilibrium: type `t` chooses the final debt with density `dens t`, and the bid for every unit
earns zero expected profit over the type and the final debt, conditional on acceptance. -/
def IsEq (κ : ℝ) (u p : ℝ → ℝ) : Prop :=
  E.base.Admissible p ∧ ∀ z ∈ Icc E.base.lo E.base.hi,
    p z * ∫ t, ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ ∂E.law =
      ∫ t, ∫ b in E.base.exec z, E.q t b * E.dens κ u p t b ∂E.base.μ ∂E.law

/-- Consumption stays in `C`, whatever admissible bids investors submit. -/
def Consumes (C : Set ℝ) : Prop :=
  ∀ p, E.base.Admissible p → ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi, E.y t + E.base.rev p b ∈ C

/-- types and final debt levels at which unit `z` is sold -/
noncomputable def sold (z : ℝ) : Measure (Θ × ℝ) := E.law.prod (E.base.μ.restrict (E.base.exec z))

/-- types and all final debt levels -/
noncomputable def all : Measure (Θ × ℝ) :=
  E.law.prod (E.base.μ.restrict (Icc E.base.lo E.base.hi))

variable {E} {κ m h : ℝ} {u : ℝ → ℝ} {C : Set ℝ} {p p' : ℝ → ℝ}

lemma nonempty_type (E : TypedAuction Θ) : Nonempty Θ := by
  have := E.prob
  exact E.law.nonempty_of_neZero

lemma Γ_nonneg (E : TypedAuction Θ) : 0 ≤ E.Γ := by
  obtain ⟨t⟩ := E.nonempty_type
  have := E.y_mem t
  linarith [this.1, this.2]

lemma Λ_nonneg (E : TypedAuction Θ) : 0 ≤ E.Λ := by
  obtain ⟨t⟩ := E.nonempty_type
  have := E.W_osc t t E.base.a a_mem E.base.a a_mem
  linarith

lemma continuousOn_u (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p) (t : Θ) :
    ContinuousOn (fun b => u (E.y t + E.base.rev p b)) (Icc E.base.lo E.base.hi) :=
  hu.comp (continuousOn_const.add (continuousOn_rev hp)) fun b hb => hC p hp t b hb

/-- the utility bound is uniform over types -/
lemma u_bound (hh : 0 ≤ h) (hm : 0 ≤ m) (hu : Economy.SlopeRange u m h C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) : ∃ B, ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi,
      |u (E.y t + E.base.rev p b)| ≤ B := by
  obtain ⟨t0⟩ := E.nonempty_type
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_rev hp)
  set c0 := E.y t0 + E.base.rev p E.base.a with hc0
  have hc0C : c0 ∈ C := hC p hp t0 _ a_mem
  refine ⟨|u c0| + (m + h) * (E.Γ + 2 * R), fun t b hb => ?_⟩
  have h1 := E.y_mem t
  have h2 := E.y_mem t0
  have h3 := hR b hb
  have h4 := hR _ (a_mem (E := E.base))
  rw [Real.norm_eq_abs, abs_le] at h3 h4
  have hd : |E.y t + E.base.rev p b - c0| ≤ E.Γ + 2 * R := by
    rw [hc0, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have key : |u (E.y t + E.base.rev p b) - u c0| ≤ (m + h) * |E.y t + E.base.rev p b - c0| := by
    rcases le_total c0 (E.y t + E.base.rev p b) with hle | hle
    · have := hu _ hc0C _ (hC p hp t b hb) hle
      have h5 := sub_nonneg.2 hle
      have h6 := mul_nonneg hm h5
      rw [abs_of_nonneg h5, abs_of_nonneg (by linarith [this.1])]
      exact this.2
    · have := hu _ (hC p hp t b hb) _ hc0C hle
      have h5 := sub_nonneg.2 hle
      have h6 := mul_nonneg hm h5
      rw [abs_sub_comm, abs_sub_comm _ c0, abs_of_nonneg h5, abs_of_nonneg (by linarith [this.1])]
      exact this.2
  have := mul_le_mul_of_nonneg_left hd (add_nonneg hm hh)
  have h7 := abs_sub_abs_le_abs_sub (u (E.y t + E.base.rev p b)) (u c0)
  linarith

/-- two-sided bounds on the weights -/
lemma wt_bounds (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) : ∃ K, ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi,
      Real.exp (-K) ≤ E.wt κ u p t b ∧ E.wt κ u p t b ≤ Real.exp K := by
  obtain ⟨B, hB⟩ := u_bound hh hm hu hC hp
  refine ⟨κ * (B + E.M), fun t b hb => ?_⟩
  have h1 := abs_le.1 (hB t b hb)
  have h2 := abs_le.1 (E.W_bdd t b hb)
  unfold wt
  constructor
  · refine Real.exp_le_exp.2 ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [h1.1, h2.1]) hκ
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [h1.2, h2.2]) hκ)

lemma all_mem : ∀ᵐ w ∂E.all, w.2 ∈ Icc E.base.lo E.base.hi := by
  have := E.base.fin
  have := E.prob
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)

lemma sold_mem (z : ℝ) : ∀ᵐ w ∂E.sold z, w.2 ∈ E.base.exec z := by
  have := E.base.fin
  have := E.prob
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (exec_meas z))

/-- the weights are jointly measurable in the type and the final debt -/
lemma joint_meas (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C) (hC : E.Consumes C)
    (hp : E.base.Admissible p) :
    AEStronglyMeasurable (fun w : Θ × ℝ => E.wt κ u p w.1 w.2) E.all := by
  have := E.base.fin
  have := E.prob
  obtain ⟨B, hB⟩ := u_bound hh hm hu hC hp
  -- `u` agrees on the reachable consumption levels with a monotone function
  set s : Set ℝ := {c | ∃ t, ∃ b ∈ Icc E.base.lo E.base.hi, c = E.y t + E.base.rev p b} with hs
  have hmono : MonotoneOn u s := by
    rintro _ ⟨t, b, hb, rfl⟩ _ ⟨t', b', hb', rfl⟩ hxy
    have := (hu _ (hC p hp t b hb) _ (hC p hp t' b' hb') hxy).1
    linarith [mul_nonneg hm (sub_nonneg.2 hxy)]
  obtain ⟨g, hg, hug⟩ := hmono.exists_monotone_extension
    ⟨-B, by rintro _ ⟨_, ⟨t, b, hb, rfl⟩, rfl⟩; exact (abs_le.1 (hB t b hb)).1⟩
    ⟨B, by rintro _ ⟨_, ⟨t, b, hb, rfl⟩, rfl⟩; exact (abs_le.1 (hB t b hb)).2⟩
  have h1 : AEMeasurable (E.base.rev p) (E.base.μ.restrict (Icc E.base.lo E.base.hi)) :=
    (continuousOn_rev hp).aemeasurable measurableSet_Icc
  have h2 : AEMeasurable (fun w : Θ × ℝ => E.y w.1 + E.base.rev p w.2) E.all :=
    (E.y_meas.comp measurable_fst).aemeasurable.add h1.comp_snd
  have h3 : AEMeasurable (fun w : Θ × ℝ => Real.exp (κ * (g (E.y w.1 + E.base.rev p w.2)
      + E.W w.1 w.2))) E.all :=
    Real.measurable_exp.comp_aemeasurable
      (((hg.measurable.comp_aemeasurable h2).add E.W_meas.aemeasurable).const_mul κ)
  refine h3.aestronglyMeasurable.congr ?_
  filter_upwards [all_mem (E := E)] with w hw
  unfold wt
  rw [hug ⟨w.1, w.2, hw, rfl⟩]

lemma slice_meas (hu : ContinuousOn u C) (hC : E.Consumes C) (hp : E.base.Admissible p) (t : Θ) :
    AEStronglyMeasurable (E.wt κ u p t) (E.base.μ.restrict (Icc E.base.lo E.base.hi)) := by
  have h2 : Measurable (E.W t) := E.W_meas.comp measurable_prodMk_left
  exact (Real.measurable_exp.comp_aemeasurable ((((continuousOn_u hu hC hp t).aemeasurable
    measurableSet_Icc).add h2.aemeasurable).const_mul κ)).aestronglyMeasurable

lemma wt_integrable (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) (t : Θ) :
    IntegrableOn (E.wt κ u p t) (Icc E.base.lo E.base.hi) E.base.μ := by
  have := E.base.fin
  obtain ⟨K, hK⟩ := wt_bounds hκ hm hh hu hC hp
  refine Integrable.of_bound (slice_meas (hu.nearLinear.continuousOn hh) hC hp t) (Real.exp K)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ E.wt κ u p t b from (Real.exp_pos _).le)]
  exact (hK t b hb).2

/-- mass of the debt interval -/
lemma mass_real : 0 < E.base.μ.real (Icc E.base.lo E.base.hi) := by
  have := E.base.fin
  exact ENNReal.toReal_pos E.mass.ne' (measure_ne_top _ _)

lemma Z_bounds {K : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) (hK : ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi,
      Real.exp (-K) ≤ E.wt κ u p t b ∧ E.wt κ u p t b ≤ Real.exp K) (t : Θ) :
    Real.exp (-K) * E.base.μ.real (Icc E.base.lo E.base.hi) ≤ E.Z κ u p t ∧
      E.Z κ u p t ≤ Real.exp K * E.base.μ.real (Icc E.base.lo E.base.hi) := by
  have := E.base.fin
  have hi := wt_integrable hκ hm hh hu hC hp t
  have hc : ∀ c : ℝ, ∫ _ in Icc E.base.lo E.base.hi, c ∂E.base.μ
      = c * E.base.μ.real (Icc E.base.lo E.base.hi) := fun c => by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  unfold Z
  rw [← hc, ← hc]
  exact ⟨setIntegral_mono_on (integrable_const _) hi measurableSet_Icc fun b hb => (hK t b hb).1,
    setIntegral_mono_on hi (integrable_const _) measurableSet_Icc fun b hb => (hK t b hb).2⟩

lemma Z_pos (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) (t : Θ) : 0 < E.Z κ u p t := by
  obtain ⟨K, hK⟩ := wt_bounds hκ hm hh hu hC hp
  exact (mul_pos (Real.exp_pos _) mass_real).trans_le (Z_bounds hκ hm hh hu hC hp hK t).1

lemma dens_pos (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) (t : Θ) (b : ℝ) : 0 < E.dens κ u p t b :=
  div_pos (Real.exp_pos _) (Z_pos hκ hm hh hu hC hp t)

lemma dens_facts (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) : ∃ c d, 0 < c ∧ (∀ t,
      ∀ b ∈ Icc E.base.lo E.base.hi, c ≤ E.dens κ u p t b ∧ E.dens κ u p t b ≤ d) ∧
    AEStronglyMeasurable (fun w : Θ × ℝ => E.dens κ u p w.1 w.2) E.all := by
  have := E.base.fin
  have := E.prob
  obtain ⟨K, hK⟩ := wt_bounds hκ hm hh hu hC hp
  have hμ := mass_real (E := E)
  refine ⟨Real.exp (-K) / (Real.exp K * E.base.μ.real (Icc E.base.lo E.base.hi)),
    Real.exp K / (Real.exp (-K) * E.base.μ.real (Icc E.base.lo E.base.hi)), by positivity,
    fun t b hb => ?_, ?_⟩
  · have hZ := Z_bounds hκ hm hh hu hC hp hK t
    have hZ0 := Z_pos hκ hm hh hu hC hp t
    have hw := hK t b hb
    exact ⟨div_le_div₀ (Real.exp_pos _ |>.le.trans hw.1) hw.1 hZ0 hZ.2,
      div_le_div₀ (Real.exp_pos _).le hw.2 (by positivity) hZ.1⟩
  · have hj := joint_meas (κ := κ) hm hh hu hC hp
    have hZm : AEStronglyMeasurable (E.Z κ u p) E.law := hj.integral_prod_right'
    exact (hj.aemeasurable.div hZm.comp_fst.aemeasurable).aestronglyMeasurable

lemma dens_integrable (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) :
    Integrable (fun w : Θ × ℝ => E.dens κ u p w.1 w.2) E.all := by
  have := E.base.fin
  have := E.prob
  obtain ⟨c, d, hc, hcd, hms⟩ := dens_facts hκ hm hh hu hC hp
  have : IsFiniteMeasure E.all := by unfold all; infer_instance
  refine Integrable.of_bound hms d ?_
  filter_upwards [all_mem (E := E)] with w hw
  have := hcd w.1 w.2 hw
  rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans this.1)]
  exact this.2

lemma q_integrable (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) :
    Integrable (fun w : Θ × ℝ => (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2) E.all := by
  refine (dens_integrable hκ hm hh hu hC hp).bdd_mul (c := E.base.D)
    (E.q_meas.sub_const _).aestronglyMeasurable ?_
  filter_upwards [all_mem (E := E)] with w hw
  have := E.q_mem w.1 w.2 hw
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2, E.base.D_nonneg]

lemma sold_le (z : ℝ) : E.sold z ≤ E.all := by
  have := E.base.fin
  have := E.prob
  exact Measure.prod_mono le_rfl (Measure.restrict_mono_set _ (exec_sub' z))

/-- integrals over types and sold final debt levels are measurable in the unit -/
lemma tail_meas {F : Θ × ℝ → ℝ} (hF : Integrable F E.all)
    (h0 : ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi, 0 ≤ F (t, b)) :
    Measurable fun z => ∫ w, F w ∂E.sold z := by
  have := E.base.fin
  have := E.prob
  have e : (fun z => ∫ w, F w ∂E.sold z)
      = fun z => ∫ b in E.base.exec z, (∫ t, F (t, b) ∂E.law) ∂E.base.μ := by
    funext z
    exact integral_prod_symm _ (hF.mono_measure (sold_le z))
  rw [e]
  exact measurable_tail (fun b hb => integral_nonneg fun t => h0 t b hb) hF.integral_prod_right

lemma sold_pos (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) {z : ℝ} (hz : 0 < E.base.μ (E.base.exec z)) :
    0 < ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z := by
  have := E.base.fin
  have := E.prob
  obtain ⟨c, d, hc, hcd, -⟩ := dens_facts hκ hm hh hu hC hp
  have hfin : IsFiniteMeasure (E.sold z) := by unfold sold; infer_instance
  have h1 : (E.sold z).real univ = E.base.μ.real (E.base.exec z) := by
    unfold sold
    rw [← univ_prod_univ, measureReal_prod_prod]; simp
  have h2 : 0 < c * E.base.μ.real (E.base.exec z) :=
    mul_pos hc (ENNReal.toReal_pos hz.ne' (measure_ne_top _ _))
  refine h2.trans_le ?_
  have h3 : ∫ _, c ∂E.sold z = c * E.base.μ.real (E.base.exec z) := by
    rw [integral_const, h1, smul_eq_mul, mul_comm]
  rw [← h3]
  refine integral_mono_ae (integrable_const _)
    ((dens_integrable hκ hm hh hu hC hp).mono_measure (sold_le z)) ?_
  filter_upwards [sold_mem (E := E) z] with w hw
  exact (hcd w.1 w.2 (exec_sub' z hw)).1

/-- The equilibrium condition as one integral over types and final debt. -/
lemma isEq_iff (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) :
    E.IsEq κ u p ↔ ∀ z ∈ Icc E.base.lo E.base.hi,
      (p z - E.base.l) * ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z
        = ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z := by
  have := E.base.fin
  have := E.prob
  have i1 := fun z => (dens_integrable hκ hm hh hu hC hp).mono_measure (sold_le z)
  have i2 := fun z => (q_integrable hκ hm hh hu hC hp).mono_measure (sold_le z)
  have i3 : ∀ z, Integrable (fun w : Θ × ℝ => E.q w.1 w.2 * E.dens κ u p w.1 w.2) (E.sold z) :=
    fun z => ((i2 z).add ((i1 z).const_mul E.base.l)).congr
      (Eventually.of_forall fun w => by simp only [Pi.add_apply]; ring)
  have e1 : ∀ z, ∫ t, ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ ∂E.law
      = ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z := fun z => (integral_prod _ (i1 z)).symm
  have e2 : ∀ z, ∫ t, ∫ b in E.base.exec z, E.q t b * E.dens κ u p t b ∂E.base.μ ∂E.law
      = ∫ w, E.q w.1 w.2 * E.dens κ u p w.1 w.2 ∂E.sold z := fun z => (integral_prod _ (i3 z)).symm
  have e3 : ∀ z, ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z
      = ∫ w, E.q w.1 w.2 * E.dens κ u p w.1 w.2 ∂E.sold z
        - E.base.l * ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z := fun z => by
    rw [← integral_const_mul, ← integral_sub (i3 z) ((i1 z).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  unfold IsEq
  simp only [e1, e2, e3]
  constructor
  · intro H z hz; have := H.2 z hz; linarith
  · intro H; exact ⟨hp, fun z hz => by have := H z hz; linarith⟩

/-- The normalisations of two types react alike, up to curvature and to disagreement about
continuation values. -/
lemma logZ_diff (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) {θ : ℝ → ℝ} {θ0 V : ℝ}
    (hθm : AEStronglyMeasurable θ (E.base.μ.restrict (Icc E.base.lo E.base.hi)))
    (hθ : ∀ b ∈ Icc E.base.lo E.base.hi, θ0 ≤ θ b ∧ θ b ≤ θ0 + V) (t t' : Θ) :
    |(Real.log (∫ b in Icc E.base.lo E.base.hi, E.wt κ u p t b * Real.exp (θ b) ∂E.base.μ)
        - Real.log (E.Z κ u p t))
      - (Real.log (∫ b in Icc E.base.lo E.base.hi, E.wt κ u p t' b * Real.exp (θ b) ∂E.base.μ)
        - Real.log (E.Z κ u p t'))| ≤ V * (κ * (h * E.Γ + E.Λ)) / 4 := by
  wlog hyy : E.y t' ≤ E.y t generalizing t t'
  · rw [abs_sub_comm]; exact this t' t (not_le.1 hyy).le
  have hG := E.Γ_nonneg
  have hL := E.Λ_nonneg
  have hae : ∀ {P : ℝ → Prop}, (∀ b ∈ Icc E.base.lo E.base.hi, P b) →
      ∀ᵐ b ∂(E.base.μ.restrict (Icc E.base.lo E.base.hi)), P b := fun hP =>
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hP)
  -- smallest relative gain of type `t` from its continuation values
  set G : Set ℝ := {v | ∃ b ∈ Icc E.base.lo E.base.hi, v = E.W t b - E.W t' b} with hGs
  have hGb : BddBelow G := ⟨E.W t E.base.a - E.W t' E.base.a - E.Λ, by
    rintro _ ⟨b, hb, rfl⟩
    linarith [E.W_osc t t' E.base.a a_mem b hb]⟩
  have hG1 : ∀ b ∈ Icc E.base.lo E.base.hi, sInf G ≤ E.W t b - E.W t' b :=
    fun b hb => csInf_le hGb ⟨b, hb, rfl⟩
  have hG2 : ∀ b ∈ Icc E.base.lo E.base.hi, E.W t b - E.W t' b ≤ sInf G + E.Λ := fun b hb => by
    have : E.W t b - E.W t' b - E.Λ ≤ sInf G := le_csInf ⟨_, _, a_mem, rfl⟩ (by
      rintro _ ⟨b', hb', rfl⟩; linarith [E.W_osc t t' b hb b' hb'])
    linarith
  refine interaction_integral (α := κ * (m * (E.y t - E.y t') + sInf G))
    (R := κ * (h * E.Γ + E.Λ)) (by positivity) (wt_integrable hκ hm hh hu hC hp t')
    (wt_integrable hκ hm hh hu hC hp t) (hae fun b _ => (Real.exp_pos _).le)
    (Z_pos hκ hm hh hu hC hp t') (Z_pos hκ hm hh hu hC hp t) hθm (hae hθ) (hae fun b hb => ?_)
  have h2 := hu _ (hC p hp t' b hb) _ (hC p hp t b hb) (by linarith)
  have e : E.y t + E.base.rev p b - (E.y t' + E.base.rev p b) = E.y t - E.y t' := by ring
  rw [e] at h2
  have h4 : E.y t - E.y t' ≤ E.Γ := by linarith [(E.y_mem t).2, (E.y_mem t').1]
  have h5 := mul_le_mul_of_nonneg_left h4 hh
  unfold wt
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (add_le_add h2.1 (hG1 b hb)) hκ
    linarith
  · refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (add_le_add (h2.2.trans (by linarith :
      (m + h) * (E.y t - E.y t') ≤ m * (E.y t - E.y t') + h * E.Γ)) (hG2 b hb)) hκ
    linarith

/-- After a change of bids the density of (type, final debt) changes by a factor whose logarithm
varies, over all types and all final debt levels at which unit `z` is sold, by at most `κ m` times
the bid changes beyond `z` plus terms from curvature and from disagreement among types. -/
lemma dens_ratio (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) (hp' : E.base.Admissible p') {z : ℝ}
    (hz : z ∈ Icc E.base.lo E.base.hi) (hne : (E.base.exec z).Nonempty) :
    ∃ α, ∀ t, ∀ b ∈ E.base.exec z,
      Real.exp α * E.dens κ u p t b ≤ E.dens κ u p' t b ∧
      E.dens κ u p' t b ≤ Real.exp (α + (κ * m * E.base.beyond (fun s => |p' s - p s|) z
        + κ * (2 * h + κ * m * (h * E.Γ + E.Λ) / 4) * ∫ s in E.base.lo..E.base.hi, |p' s - p s|))
          * E.dens κ u p t b := by
  have hG := E.Γ_nonneg
  have hL := E.Λ_nonneg
  set S := ∫ s in E.base.lo..E.base.hi, |p' s - p s| with hS
  set Bz := E.base.beyond (fun s => |p' s - p s|) z with hBz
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
  -- change of log weights of type `t`
  set ψ : Θ → ℝ → ℝ := fun t b =>
    κ * (u (E.y t + E.base.rev p' b) - u (E.y t + E.base.rev p b)) with hψ
  set θ : ℝ → ℝ := fun b => κ * (m * r b) with hθ
  have hψθ : ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi,
      κ * (h * r b1) ≤ ψ t b - θ b ∧ ψ t b - θ b ≤ κ * (h * r b2) := by
    intro t b hb
    have e : E.y t + E.base.rev p' b - (E.y t + E.base.rev p b) = r b := by simp only [hr]; ring
    have key : h * r b1 ≤ u (E.y t + E.base.rev p' b) - u (E.y t + E.base.rev p b) - m * r b ∧
        u (E.y t + E.base.rev p' b) - u (E.y t + E.base.rev p b) - m * r b ≤ h * r b2 := by
      have k1 := mul_le_mul_of_nonneg_left (r1 b hb) hh
      have k2 := mul_le_mul_of_nonneg_left (r2 b hb) hh
      have k3 := mul_nonpos_of_nonneg_of_nonpos hh r10
      have k4 := mul_nonneg hh r20
      rcases le_total (E.y t + E.base.rev p b) (E.y t + E.base.rev p' b) with hle | hle
      · have := hu _ (hC p hp t b hb) _ (hC p' hp' t b hb) hle
        rw [e] at this
        constructor <;> linarith [this.1, this.2]
      · have := hu _ (hC p' hp' t b hb) _ (hC p hp t b hb) hle
        have e' : E.y t + E.base.rev p b - (E.y t + E.base.rev p' b) = -r b := by rw [← e]; ring
        rw [e'] at this
        constructor <;> linarith [this.1, this.2]
    have k1 := mul_le_mul_of_nonneg_left key.1 hκ
    have k2 := mul_le_mul_of_nonneg_left key.2 hκ
    simp only [hψ, hθ]
    constructor <;> linarith
  have hww : ∀ t b, E.wt κ u p' t b = Real.exp (ψ t b) * E.wt κ u p t b := fun t b => by
    unfold wt; rw [← Real.exp_add]; congr 1; simp only [hψ]; ring
  -- change of the normalisation
  set ζ : Θ → ℝ := fun t => Real.log (E.Z κ u p' t) - Real.log (E.Z κ u p t) with hζ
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
  have hζ1 : ∀ t,
      κ * (h * r b1) ≤ ζ t - (Real.log (∫ b in Icc E.base.lo E.base.hi,
          E.wt κ u p t b * Real.exp (θ b) ∂E.base.μ) - Real.log (E.Z κ u p t)) ∧
      ζ t - (Real.log (∫ b in Icc E.base.lo E.base.hi,
          E.wt κ u p t b * Real.exp (θ b) ∂E.base.μ) - Real.log (E.Z κ u p t))
        ≤ κ * (h * r b2) := by
    intro t
    have hi := wt_integrable hκ hm hh hu hC hp t
    have hw0 : ∀ᵐ b ∂(E.base.μ.restrict (Icc E.base.lo E.base.hi)), 0 ≤ E.wt κ u p t b :=
      Eventually.of_forall fun b => (Real.exp_pos _).le
    have ht := integrable_tilt hi hθm hθB 1
    have hpos := integral_tilt_pos hi hw0 (Z_pos hκ hm hh hu hC hp t) hθm hθB 1
    simp only [one_mul] at ht hpos
    have := log_integral_mono (δ1 := κ * (h * r b1)) (δ2 := κ * (h * r b2)) ht
      (wt_integrable hκ hm hh hu hC hp' t) hpos
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => by
        have h1 := hψθ t b hb
        have hw : 0 < E.wt κ u p t b := Real.exp_pos _
        have e : E.wt κ u p' t b
            = Real.exp (ψ t b - θ b) * (E.wt κ u p t b * Real.exp (θ b)) := by
          rw [hww, Real.exp_sub]; field_simp
        rw [e]
        exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1.1) (by positivity),
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1.2) (by positivity)⟩))
    simp only [hζ]
    unfold Z at this ⊢
    constructor <;> linarith [this.1, this.2]
  -- oscillation over types and final debt
  set ω := κ * m * Bz + κ * (2 * h + κ * m * (h * E.Γ + E.Λ) / 4) * S with hω
  have osc : ∀ t t', ∀ b ∈ E.base.exec z, ∀ b' ∈ E.base.exec z,
      (ψ t b - ζ t) - (ψ t' b' - ζ t') ≤ ω := by
    intro t t' b hb b' hb'
    have a1 := (hψθ t b (exec_sub hz hb)).2
    have a2 := (hψθ t' b' (exec_sub hz hb')).1
    have a3 := (hζ1 t).1
    have a4 := (hζ1 t').2
    have a5 := (abs_le.1 (logZ_diff hκ hm hh hu hC hp hθm hθr t t')).1
    have a6 : θ b - θ b' ≤ κ * m * Bz := by
      have := mul_le_mul_of_nonneg_left (rB b hb b' hb') hκm
      simp only [hθ]; linarith
    have a7 : κ * (h * r b2) - κ * (h * r b1) ≤ κ * h * S := by
      have := mul_le_mul_of_nonneg_left r12 (mul_nonneg hκ hh); linarith
    have a8 : κ * (m * (r b2 - r b1)) * (κ * (h * E.Γ + E.Λ)) / 4
        ≤ κ * m * S * (κ * (h * E.Γ + E.Λ)) / 4 := by
      have h1 := mul_le_mul_of_nonneg_left r12 hκm
      have h2 : κ * (m * (r b2 - r b1)) * (κ * (h * E.Γ + E.Λ))
          ≤ κ * m * S * (κ * (h * E.Γ + E.Λ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have e : ω = κ * m * Bz + 2 * (κ * h * S) + κ * m * S * (κ * (h * E.Γ + E.Λ)) / 4 := by
      rw [hω]; ring
    rw [e]
    linarith
  obtain ⟨b0, hb0⟩ := hne
  obtain ⟨t0⟩ := E.nonempty_type
  set V : Set ℝ := {v | ∃ t, ∃ b ∈ E.base.exec z, v = ψ t b - ζ t} with hV
  have hVb : BddBelow V := by
    refine ⟨ψ t0 b0 - ζ t0 - ω, ?_⟩
    rintro _ ⟨t, b, hb, rfl⟩
    linarith [osc t0 t b0 hb0 b hb]
  have hα1 : ∀ t, ∀ b ∈ E.base.exec z, sInf V ≤ ψ t b - ζ t :=
    fun t b hb => csInf_le hVb ⟨t, b, hb, rfl⟩
  have hα2 : ∀ t, ∀ b ∈ E.base.exec z, ψ t b - ζ t ≤ sInf V + ω := fun t b hb => by
    have : ψ t b - ζ t - ω ≤ sInf V := le_csInf ⟨_, t0, b0, hb0, rfl⟩ (by
      rintro _ ⟨t', b', hb', rfl⟩; linarith [osc t t' b hb b' hb'])
    linarith
  refine ⟨sInf V, fun t b hb => ?_⟩
  have hratio : E.dens κ u p' t b = Real.exp (ψ t b - ζ t) * E.dens κ u p t b := by
    have z1 := Z_pos hκ hm hh hu hC hp t
    have z2 := Z_pos hκ hm hh hu hC hp' t
    have e : Real.exp (ζ t) = E.Z κ u p' t / E.Z κ u p t := by
      simp only [hζ]; rw [Real.exp_sub, Real.exp_log z1, Real.exp_log z2]
    unfold dens
    rw [hww, Real.exp_sub, e]; field_simp
  have hq0 := (dens_pos hκ hm hh hu hC hp t b).le
  rw [hratio]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hα1 t b hb)) hq0,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hα2 t b hb)) hq0⟩

/-- Break-even bids when the bids are `p`; units that are never sold get the bid `l`. -/
noncomputable def respond (E : TypedAuction Θ) (κ : ℝ) (u p : ℝ → ℝ) (z : ℝ) : ℝ :=
  E.base.l + (∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z)
    / ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z

lemma respond_admissible (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) : E.base.Admissible (E.respond κ u p) := by
  have i1 := dens_integrable hκ hm hh hu hC hp
  have i2 := q_integrable hκ hm hh hu hC hp
  have w0 := fun t b => (dens_pos hκ hm hh hu hC hp t b).le
  have h0 : ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi, 0 ≤ (E.q t b - E.base.l) * E.dens κ u p t b :=
    fun t b hb => mul_nonneg (sub_nonneg.2 (E.q_mem t b hb).1) (w0 t b)
  refine ⟨((tail_meas i2 h0).div (tail_meas i1 fun t b _ => w0 t b)).const_add _, fun z _ => ?_⟩
  have j1 := i1.mono_measure (sold_le z)
  have j2 := i2.mono_measure (sold_le z)
  have a1 : 0 ≤ ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z := integral_nonneg fun w => w0 _ _
  have a2 : 0 ≤ ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [sold_mem (E := E) z] with w hw using h0 _ _ (exec_sub' z hw)
  have a3 : ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z
      ≤ E.base.D * ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z := by
    rw [← integral_const_mul]
    refine integral_mono_ae j2 (j1.const_mul _) ?_
    filter_upwards [sold_mem (E := E) z] with w hw
    exact mul_le_mul_of_nonneg_right (by linarith [(E.q_mem w.1 w.2 (exec_sub' z hw)).2]) (w0 _ _)
  unfold respond
  constructor
  · linarith [div_nonneg a2 a1]
  · linarith [div_le_of_le_mul₀ a1 E.base.D_nonneg a3]

/-- On units that can be sold the response is the break-even bid. -/
lemma respond_eq (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) {z : ℝ} (hpos : 0 < E.base.μ (E.base.exec z)) :
    (E.respond κ u p z - E.base.l) * ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z
      = ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z := by
  have hI := sold_pos hκ hm hh hu hC hp hpos
  unfold respond
  rw [add_sub_cancel_left]; field_simp

lemma sold_zero {z : ℝ} (h0 : E.base.μ (E.base.exec z) = 0) : E.sold z = 0 := by
  have := E.base.fin
  have := E.prob
  unfold sold
  rw [Measure.restrict_eq_zero.2 h0, Measure.prod_zero]

/-- The response of break-even bids satisfies the bounds of `Response`. -/
theorem response (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) : Response E.base (E.respond κ u) (κ * m * E.base.D / 4)
      (κ * (2 * h + κ * m * (h * E.Γ + E.Λ) / 4) * E.base.D / 4) := by
  have hD := E.base.D_nonneg
  have hG := E.Γ_nonneg
  have hL := E.Λ_nonneg
  refine ⟨by positivity, by positivity, fun p hp => respond_admissible hκ hm hh hu hC hp,
    fun p z hp hz => ?_, fun p p' hp hp' z hz => ?_⟩
  · have : E.base.exec z = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro b hb
      apply hz
      unfold exec at hb
      split_ifs at hb with ha
      · exact ⟨E.base.hlo.trans ha, hb.1.trans hb.2⟩
      · exact ⟨hb.1.trans hb.2, (not_le.1 ha).le.trans E.base.hhi⟩
    unfold respond; rw [sold_zero (by rw [this]; simp)]; simp
  · have b0 : 0 ≤ E.base.beyond (fun s => |p' s - p s|) z := by
      unfold beyond; split_ifs
      · exact intervalIntegral.integral_nonneg hz.2 fun _ _ => abs_nonneg _
      · exact intervalIntegral.integral_nonneg hz.1 fun _ _ => abs_nonneg _
    have b1 : 0 ≤ ∫ s in E.base.lo..E.base.hi, |p' s - p s| :=
      intervalIntegral.integral_nonneg (E.base.hlo.trans E.base.hhi) fun _ _ => abs_nonneg _
    rcases eq_or_ne (E.base.μ (E.base.exec z)) 0 with h0 | h0
    · unfold respond
      rw [sold_zero h0]
      simp only [integral_zero_measure, div_zero, sub_self, abs_zero]
      positivity
    · have hpos := pos_iff_ne_zero.2 h0
      obtain ⟨α, hα⟩ := dens_ratio hκ hm hh hu hC hp hp' hz (nonempty_of_measure_ne_zero h0)
      have := mean_shift_gen (ν := E.sold z) (q := fun w => E.q w.1 w.2 - E.base.l) (l := 0)
        (D := E.base.D) (α := α) (ω := κ * m * E.base.beyond (fun s => |p' s - p s|) z
          + κ * (2 * h + κ * m * (h * E.Γ + E.Λ) / 4) * ∫ s in E.base.lo..E.base.hi, |p' s - p s|)
        (by positivity)
        ((dens_integrable hκ hm hh hu hC hp).mono_measure (sold_le z))
        ((dens_integrable hκ hm hh hu hC hp').mono_measure (sold_le z))
        ((q_integrable hκ hm hh hu hC hp).mono_measure (sold_le z))
        ((q_integrable hκ hm hh hu hC hp').mono_measure (sold_le z))
        (sold_pos hκ hm hh hu hC hp hpos) (sold_pos hκ hm hh hu hC hp' hpos)
        (Eventually.of_forall fun w => (dens_pos hκ hm hh hu hC hp w.1 w.2).le)
        (by
          filter_upwards [sold_mem (E := E) z] with w hw
          have := E.q_mem w.1 w.2 (exec_sub' z hw)
          constructor <;> linarith [this.1, this.2])
        (by filter_upwards [sold_mem (E := E) z] with w hw using hα w.1 w.2 hw)
      unfold respond
      rw [add_sub_add_left_eq_sub]
      refine this.trans (le_of_eq ?_)
      ring

/-- Bids that raise the same revenue at every debt level induce the same choices of every type. -/
lemma dens_congr (h : ∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p b = E.base.rev p' b) (t : Θ)
    {b : ℝ} (hb : b ∈ Icc E.base.lo E.base.hi) : E.dens κ u p t b = E.dens κ u p' t b := by
  have h1 : ∀ b ∈ Icc E.base.lo E.base.hi, E.wt κ u p t b = E.wt κ u p' t b := fun b hb => by
    unfold wt; rw [h b hb]
  have h2 : E.Z κ u p t = E.Z κ u p' t := setIntegral_congr_fun measurableSet_Icc h1
  unfold dens; rw [h1 b hb, h2]

lemma respond_congr (h : ∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p b = E.base.rev p' b) (z : ℝ) :
    E.respond κ u p z = E.respond κ u p' z := by
  have h3 : ∀ t, ∀ b ∈ Icc E.base.lo E.base.hi, E.dens κ u p t b = E.dens κ u p' t b :=
    fun t b hb => dens_congr h t hb
  have e1 : ∫ w, E.dens κ u p w.1 w.2 ∂E.sold z = ∫ w, E.dens κ u p' w.1 w.2 ∂E.sold z := by
    refine integral_congr_ae ?_
    filter_upwards [sold_mem (E := E) z] with w hw using h3 _ _ (exec_sub' z hw)
  have e2 : ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p w.1 w.2 ∂E.sold z
      = ∫ w, (E.q w.1 w.2 - E.base.l) * E.dens κ u p' w.1 w.2 ∂E.sold z := by
    refine integral_congr_ae ?_
    filter_upwards [sold_mem (E := E) z] with w hw
    rw [h3 _ _ (exec_sub' z hw)]
  unfold respond
  rw [e1, e2]

/-- Every unit strictly inside the debt interval can be sold or bought back. -/
lemma interior_pos {z : ℝ} (hz : z ∈ Ioo E.base.lo E.base.hi) : 0 < E.base.μ (E.base.exec z) := by
  unfold exec
  split_ifs with ha
  · exact E.base.up_pos z ⟨ha, hz.2⟩
  · exact E.base.dn_pos z ⟨hz.1, (not_le.1 ha).le⟩

/-- **Existence and uniqueness with a private type and continuous debt.** The type affects income,
continuation values and the value of debt. Marginal utility lies between `m > 0` and `m + h`, net
income varies by `Γ` across types, and types disagree by at most `Λ` about differences of
continuation values. If `(2 h + κ m (h Γ + Λ) / 4) (exp (κ m D (hi - lo) / 4) - 1) < m`, an
equilibrium exists; all equilibria raise the same revenue at every final debt level, give every type
the same choice density, and have the same bid for every unit traded with positive probability. -/
theorem exists_unique (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hsmall : (2 * h + κ * m * (h * E.Γ + E.Λ) / 4)
      * (Real.exp (κ * m * E.base.D * (E.base.hi - E.base.lo) / 4) - 1) < m) :
    ∃ p, E.IsEq κ u p ∧ ∀ p', E.IsEq κ u p' →
      (∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p' b = E.base.rev p b) ∧
      (∀ t, ∀ b ∈ Icc E.base.lo E.base.hi, E.dens κ u p' t b = E.dens κ u p t b) ∧
        ∀ z ∈ Icc E.base.lo E.base.hi, 0 < E.base.μ (E.base.exec z) → p' z = p z := by
  have hG := E.Γ_nonneg
  have hL := E.Λ_nonneg
  have hle := E.base.hlo.trans E.base.hhi
  have H := response hκ hm.le hh hu hC
  obtain ⟨r, ρ, hr, hρ, h1, h2⟩ := exists_rate (h := 2 * h + κ * m * (h * E.Γ + E.Λ) / 4) hκ hm
    (by positivity) E.base.D_nonneg (sub_nonneg.2 hle) hsmall
  obtain ⟨p, hp, hfix⟩ := H.exists_fixed hr hρ h1 h2
  have hpe : E.IsEq κ u p := by
    rw [isEq_iff hκ hm.le hh hu hC hp]
    intro z hz
    rcases eq_or_ne (E.base.μ (E.base.exec z)) 0 with h0 | h0
    · rw [sold_zero h0]; simp
    · rw [← respond_eq hκ hm.le hh hu hC hp (pos_iff_ne_zero.2 h0), hfix z hz]
  refine ⟨p, hpe, fun p' hp' => ?_⟩
  have hp'a := hp'.1
  -- on units that can be sold the equilibrium bid is the response
  have hsold : ∀ z ∈ Icc E.base.lo E.base.hi, 0 < E.base.μ (E.base.exec z) →
      E.respond κ u p' z = p' z := by
    intro z hz hpos
    have a1 := (isEq_iff hκ hm.le hh hu hC hp'a).1 hp' z hz
    have a2 := respond_eq hκ hm.le hh hu hC hp'a hpos
    rw [← a1] at a2
    have := mul_right_cancel₀ (sold_pos hκ hm.le hh hu hC hp'a hpos).ne' a2
    linarith
  set p2 := E.respond κ u p' with hp2
  have hp2a : E.base.Admissible p2 := respond_admissible hκ hm.le hh hu hC hp'a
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
  have hr' : ∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p' b = E.base.rev p b := by
    intro b hb
    rw [hrev b hb]
    unfold rev
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact heq t (ordConnected_Icc.uIcc_subset a_mem hb ht)
  refine ⟨hr', fun t b hb => dens_congr hr' t hb, fun z hz hpos => ?_⟩
  rw [← hsold z hz hpos]; exact heq z hz

/-- **CRRA utility and types that agree on relative continuation values** (`Λ = 0`; private
spending is the leading case). If consumption stays in `[c0, c1]`, `c0 > 0`, an equilibrium exists
and is unique for all small `γ ≥ 0`. More generally the condition at `γ = 0` is
`κ Λ (exp (κ D (hi - lo) / 4) - 1) < 4`. -/
theorem crra_exists_unique (E : TypedAuction Θ) {κ c0 c1 : ℝ} (hκ : 0 ≤ κ) (hc0 : 0 < c0)
    (hc : c0 ≤ c1) (hC : E.Consumes (Icc c0 c1))
    (hΛ : κ * E.Λ * (Real.exp (κ * E.base.D * (E.base.hi - E.base.lo) / 4) - 1) < 4) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃ p, E.IsEq κ (crra γ) p ∧ ∀ p', E.IsEq κ (crra γ) p' →
      (∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p' b = E.base.rev p b) ∧
      (∀ t, ∀ b ∈ Icc E.base.lo E.base.hi, E.dens κ (crra γ) p' t b = E.dens κ (crra γ) p t b) ∧
        ∀ z ∈ Icc E.base.lo E.base.hi, 0 < E.base.μ (E.base.exec z) → p' z = p z := by
  have hc1 : 0 < c1 := hc0.trans_le hc
  have cont : ∀ c : ℝ, 0 < c → ContinuousAt (fun γ : ℝ => c ^ (-γ)) 0 := fun c h =>
    (Real.continuousAt_const_rpow h.ne').comp continuous_neg.continuousAt
  set F : ℝ → ℝ := fun γ => (2 * (c0 ^ (-γ) - c1 ^ (-γ))
      + κ * c1 ^ (-γ) * ((c0 ^ (-γ) - c1 ^ (-γ)) * E.Γ + E.Λ) / 4)
      * (Real.exp (κ * c1 ^ (-γ) * E.base.D * (E.base.hi - E.base.lo) / 4) - 1) - c1 ^ (-γ) with hFd
  have hF : ContinuousAt F 0 := by
    have h0 := cont c0 hc0
    have h1 := cont c1 hc1
    exact (((continuousAt_const.mul (h0.sub h1)).add (((continuousAt_const.mul h1).mul
      (((h0.sub h1).mul continuousAt_const).add continuousAt_const)).div_const 4)).mul
      ((Real.continuous_exp.continuousAt.comp ((((continuousAt_const.mul h1).mul
        continuousAt_const).mul continuousAt_const).div_const 4)).sub continuousAt_const)).sub h1
  have hneg : F 0 < 0 := by
    simp only [hFd, neg_zero, Real.rpow_zero, sub_self, mul_zero, zero_mul, zero_add, mul_one]
    linarith
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (gt_mem_nhds hneg))
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  have := h (y := γ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h1)
  simp only [hFd] at this
  refine exists_unique hκ (Real.rpow_pos_of_pos hc1 _) ?_ (crra_slopeRange h0 hc0) hC (by linarith)
  rw [sub_nonneg]
  exact Real.rpow_le_rpow_of_nonpos hc0 hc (by linarith)

/-! ### Posterior beliefs -/

/-- Investors' posterior about the type given that the bid for unit `z` is accepted. -/
noncomputable def posterior (E : TypedAuction Θ) (κ : ℝ) (u p : ℝ → ℝ) (z : ℝ) (A : Set Θ) : ℝ :=
  (∫ t in A, ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ ∂E.law)
    / ∫ t, ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ ∂E.law

/-- Bids that raise the same revenue at every debt level induce the same posterior beliefs. -/
theorem posterior_congr (h : ∀ b ∈ Icc E.base.lo E.base.hi, E.base.rev p b = E.base.rev p' b)
    (z : ℝ) (A : Set Θ) : E.posterior κ u p z A = E.posterior κ u p' z A := by
  have h1 : ∀ t, ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ
      = ∫ b in E.base.exec z, E.dens κ u p' t b ∂E.base.μ := fun t =>
    setIntegral_congr_fun (exec_meas z) fun b hb => dens_congr h t (exec_sub' z hb)
  unfold posterior
  simp only [h1]

/-- The acceptance probability of every unit strictly inside the debt interval is positive. -/
theorem accept_pos (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : E.Consumes C) (hp : E.base.Admissible p) {z : ℝ} (hz : z ∈ Ioo E.base.lo E.base.hi) :
    0 < ∫ t, ∫ b in E.base.exec z, E.dens κ u p t b ∂E.base.μ ∂E.law := by
  have := E.base.fin
  have := E.prob
  have := sold_pos hκ hm hh hu hC hp (interior_pos hz)
  unfold sold at this
  rwa [integral_prod _ ((dens_integrable hκ hm hh hu hC hp).mono_measure (sold_le z))] at this

end TypedAuction

end OR02
