import OR01Sharp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# O-R01, continuous debt: at most one equilibrium

Debt is chosen from an interval `[lo, hi]` that contains the residual debt `a`. The taste noise is a
continuous logit: the density of the choice with respect to a finite reference measure `μ` is
proportional to `exp (κ value)`. `μ` may have atoms, so finite debt grids are included. Bids are a
schedule `p z`; the unit at `z ≥ a` is sold iff the final debt is at least `z`, the unit at `z < a` is
bought back iff the final debt is at most `z`; revenue is `∫ p` from `a` to the final debt.
-/

open MeasureTheory Set Filter Topology

namespace OR01

/-! ### A Gronwall inequality for integrable functions -/

lemma integral_gronwall {e : ℝ → ℝ} {T A c : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (he0 : ∀ t ∈ Ioo 0 T, 0 ≤ e t) (hi : IntervalIntegrable e volume 0 T)
    (h : ∀ t ∈ Ioo 0 T, e t ≤ A * (∫ s in (0 : ℝ)..t, e s) + c) :
    ∫ s in (0 : ℝ)..T, e s ≤ gronwallBound 0 A c T := by
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, e s with hF
  have hsub : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable e volume x y := fun x y h0 h1 h2 =>
    hi.mono_set (by rw [uIcc_of_le h1, uIcc_of_le hT]; exact Icc_subset_Icc h0 h2)
  have hcont : ContinuousOn F (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := e) (a := 0) (b := T)
      (by rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi)
    rwa [uIcc_of_le hT] at this
  have hstep : ∀ x ∈ Ico 0 T, ∀ z ∈ Ioo x T, F z - F x ≤ (z - x) * (A * F z + c) := by
    intro x hx z hz
    have h1 : F z - F x = ∫ s in x..z, e s := by
      simp only [hF]
      rw [intervalIntegral.integral_interval_sub_left (hsub 0 z le_rfl (hx.1.trans hz.1.le) hz.2.le)
        (hsub 0 x le_rfl hx.1 hx.2.le)]
    rw [h1]
    have h2 : ∫ s in x..z, e s ≤ ∫ _ in x..z, (A * F z + c) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hz.1.le (hsub x z hx.1 hz.1.le hz.2.le)
        intervalIntegrable_const fun s hs => ?_
      have hs' : s ∈ Ioo 0 T := ⟨hx.1.trans_lt hs.1, hs.2.trans hz.2⟩
      refine (h s hs').trans ?_
      have h3 : F s ≤ F z := by
        have h4 : F z - F s = ∫ r in s..z, e r := by
          simp only [hF]
          rw [intervalIntegral.integral_interval_sub_left
            (hsub 0 z le_rfl (hx.1.trans hz.1.le) hz.2.le) (hsub 0 s le_rfl hs'.1.le hs'.2.le)]
        have h5 : 0 ≤ ∫ r in s..z, e r :=
          intervalIntegral.integral_nonneg_of_ae_restrict hs.2.le (by
            rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            have : ∀ᵐ r : ℝ, r ≠ z := by simp [ae_iff, measure_singleton]
            filter_upwards [this] with r hr hrs
            exact he0 r ⟨hs'.1.trans_le hrs.1, (lt_of_le_of_ne hrs.2 hr).trans hz.2⟩)
        linarith
      have := mul_le_mul_of_nonneg_left h3 hA
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact h2
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := F) (f' := fun x => A * F x + c)
    (δ := 0) (K := A) (ε := c) (a := 0) (b := T) hcont ?_ (by simp [hF]) (fun x _ => le_rfl)
    T ⟨hT, le_rfl⟩
  · simpa using key
  · intro x hx r hr
    refine Eventually.frequently ?_
    have hc : Tendsto (fun z => A * F z + c) (𝓝[>] x) (𝓝 (A * F x + c)) := by
      have h1 : ContinuousWithinAt F (Ioi x ∩ Iio T) x :=
        (hcont x ⟨hx.1, hx.2.le⟩).mono fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le⟩
      have h2 : Tendsto F (𝓝[>] x) (𝓝 (F x)) := by
        have := h1.tendsto
        rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2))] at this
      exact (h2.const_mul A).add_const c
    filter_upwards [hc.eventually (gt_mem_nhds hr), Ioo_mem_nhdsGT hx.2] with z hz1 hz2
    have h3 : 0 < z - x := sub_pos.2 hz2.1
    calc (z - x)⁻¹ * (F z - F x) ≤ (z - x)⁻¹ * ((z - x) * (A * F z + c)) :=
          mul_le_mul_of_nonneg_left (hstep x hx z hz2) (inv_nonneg.2 h3.le)
      _ = A * F z + c := by field_simp
      _ < r := hz1

lemma gronwallBound_scale (A c T : ℝ) : gronwallBound 0 A c T = c * gronwallBound 0 A 1 T := by
  unfold gronwallBound
  split_ifs <;> ring

lemma gronwallBound_add_le {A s t : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gronwallBound 0 A 1 s + gronwallBound 0 A 1 t ≤ gronwallBound 0 A 1 (s + t) := by
  unfold gronwallBound
  split_ifs with h
  · linarith
  · have hA' : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
    have h1 : 1 ≤ Real.exp (A * s) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ Real.exp (A * t) := Real.one_le_exp (by positivity)
    have h3 : Real.exp (A * (s + t)) = Real.exp (A * s) * Real.exp (A * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    have h4 : 0 ≤ (Real.exp (A * s) - 1) * (Real.exp (A * t) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h5 : 0 < 1 / A := by positivity
    nlinarith [mul_nonneg h5.le h4]

/-! ### Conditional expectations under a change of log weights -/

lemma two_point {P N P' N' ω : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hS : 0 < P + N) (hP' : 0 ≤ P')
    (hN' : 0 ≤ N') (hS' : 0 < P' + N') (hω : 0 ≤ ω) (h : P' * N ≤ Real.exp ω * P * N') :
    P' / (P' + N') - P / (P + N) ≤ ω / 4 := by
  rcases hP.eq_or_lt with rfl | hP0
  · have hN0 : 0 < N := by linarith
    have : P' = 0 := by
      have h1 : P' * N ≤ 0 := by simpa using h
      nlinarith
    subst this; simp; positivity
  rcases hN.eq_or_lt with rfl | hN0
  · have h1 : P' / (P' + N') ≤ 1 := by rw [div_le_one hS']; linarith
    have h2 : P / (P + 0) = 1 := by rw [add_zero, div_self hP0.ne']
    rw [h2]; linarith
  have h1 : P' / (P' + N') ≤ P * Real.exp ω / (P * Real.exp ω + N) := by
    rw [div_le_div_iff₀ hS' (by positivity)]
    nlinarith
  have h2 := avg_lip (s := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty ![P, N] ![1, 0]
    ![ω, 0] (D := 1) (W := ω) (by intro i _; fin_cases i <;> simp [hP0, hN0])
    (by intro i _ j _; fin_cases i <;> fin_cases j <;> simp)
    (by intro i _ j _; fin_cases i <;> fin_cases j <;> simp [hω])
  simp only [avg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, Real.exp_zero, one_mul] at h2
  linarith [(abs_le.1 h2).2]

/-- A conditional mean of `q ∈ [l, l + D]` moves by at most `D ω / 4` when the weights are multiplied
by a factor between `exp α` and `exp (α + ω)`. -/
lemma mean_shift {ν : Measure ℝ} {q w w' : ℝ → ℝ} {l D ω α : ℝ} (hω : 0 ≤ ω)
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

/-! ### The auction with continuous debt -/

/-- One auction with known public spending and debt in `[lo, hi]`; `a` is the residual debt, `Y`
income net of spending and debt service, `q` the discounted expected value of a unit of debt, `W` the
discounted expected continuation value. Every open tail has positive reference mass, that is,
`[lo, hi]` is the convex hull of the support of `μ` and `a`. -/
structure Auction where
  lo : ℝ
  a : ℝ
  hi : ℝ
  hlo : lo ≤ a
  hhi : a ≤ hi
  μ : Measure ℝ
  fin : IsFiniteMeasure μ
  up_pos : ∀ z ∈ Ico a hi, 0 < μ (Icc z hi)
  dn_pos : ∀ z ∈ Ioc lo a, 0 < μ (Icc lo z)
  Y : ℝ
  q : ℝ → ℝ
  q_meas : Measurable q
  l : ℝ
  D : ℝ
  q_mem : ∀ b ∈ Icc lo hi, l ≤ q b ∧ q b ≤ l + D
  W : ℝ → ℝ
  W_meas : Measurable W
  M : ℝ
  W_bdd : ∀ b ∈ Icc lo hi, |W b| ≤ M

namespace Auction

variable (E : Auction)

/-- Final debt levels at which the bid for unit `z` is executed. -/
noncomputable def exec (z : ℝ) : Set ℝ := if E.a ≤ z then Icc z E.hi else Icc E.lo z

/-- Auction revenue at final debt `b`; negative for buybacks. -/
noncomputable def rev (p : ℝ → ℝ) (b : ℝ) : ℝ := ∫ z in E.a..b, p z

/-- Logit weight of final debt `b`. -/
noncomputable def weight (κ : ℝ) (u : ℝ → ℝ) (p : ℝ → ℝ) (b : ℝ) : ℝ :=
  Real.exp (κ * (u (E.Y + E.rev p b) + E.W b))

/-- Admissible bid schedules: measurable, between the worst and best value of a unit of debt. -/
def Admissible (p : ℝ → ℝ) : Prop := Measurable p ∧ ∀ z ∈ Icc E.lo E.hi, E.l ≤ p z ∧ p z ≤ E.l + E.D

/-- Zero expected profit of every bid, conditional on execution, when the final debt is drawn from
the logit law induced by the bids. -/
def IsEq (κ : ℝ) (u : ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  E.Admissible p ∧ ∀ z ∈ Icc E.lo E.hi,
    p z * ∫ b in E.exec z, E.weight κ u p b ∂E.μ = ∫ b in E.exec z, E.q b * E.weight κ u p b ∂E.μ

variable {E} {κ m h : ℝ} {u : ℝ → ℝ} {C : Set ℝ} {p p' : ℝ → ℝ}

lemma exec_sub {z : ℝ} (hz : z ∈ Icc E.lo E.hi) : E.exec z ⊆ Icc E.lo E.hi := by
  unfold exec; split_ifs
  · exact Icc_subset_Icc hz.1 le_rfl
  · exact Icc_subset_Icc le_rfl hz.2

lemma exec_sub' (z : ℝ) : E.exec z ⊆ Icc E.lo E.hi := by
  unfold exec; split_ifs with h
  · exact Icc_subset_Icc (E.hlo.trans h) le_rfl
  · exact Icc_subset_Icc le_rfl ((not_le.1 h).le.trans E.hhi)

lemma exec_meas (z : ℝ) : MeasurableSet (E.exec z) := by
  unfold exec; split_ifs <;> exact measurableSet_Icc

lemma a_mem : E.a ∈ Icc E.lo E.hi := ⟨E.hlo, E.hhi⟩

lemma Admissible.integrable (hp : E.Admissible p) : IntegrableOn p (Icc E.lo E.hi) volume := by
  refine Measure.integrableOn_of_bounded (M := |E.l| + |E.l + E.D|) (by simp)
    hp.1.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun z hz => ?_
  have := hp.2 z hz
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le E.l, abs_nonneg (E.l + E.D), this.1]
  · linarith [le_abs_self (E.l + E.D), abs_nonneg E.l, this.2]

lemma ii {f : ℝ → ℝ} (hf : IntegrableOn f (Icc E.lo E.hi) volume) {x y : ℝ}
    (hx : x ∈ Icc E.lo E.hi) (hy : y ∈ Icc E.lo E.hi) : IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff]
  refine hf.mono_set (uIoc_subset_uIcc.trans ?_)
  exact ordConnected_Icc.uIcc_subset hx hy

lemma continuousOn_rev (hp : E.Admissible p) : ContinuousOn (E.rev p) (Icc E.lo E.hi) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := p) (a := E.a)
    (b₁ := E.lo) (b₂ := E.hi)
    (ii hp.integrable ⟨le_rfl, E.hlo.trans E.hhi⟩ ⟨E.hlo.trans E.hhi, le_rfl⟩)
    (by rw [uIcc_of_le (E.hlo.trans E.hhi)]; exact a_mem)
  rwa [uIcc_of_le (E.hlo.trans E.hhi)] at h

/-- everything we need about the logit weights on an execution set -/
lemma weight_facts (hp : E.Admissible p) (hu : ContinuousOn u C)
    (hC : ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C) {z : ℝ} (hz : z ∈ Icc E.lo E.hi)
    (hκ : 0 ≤ κ) :
    Integrable (E.weight κ u p) (E.μ.restrict (E.exec z)) ∧
    Integrable (fun b => E.q b * E.weight κ u p b) (E.μ.restrict (E.exec z)) ∧
    (0 < E.μ (E.exec z) → 0 < ∫ b in E.exec z, E.weight κ u p b ∂E.μ) := by
  have := E.fin
  have hc : ContinuousOn (fun b => u (E.Y + E.rev p b)) (Icc E.lo E.hi) :=
    hu.comp (continuousOn_const.add (continuousOn_rev hp)) hC
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (E.weight κ u p) (E.μ.restrict (E.exec z)) := by
    have h1 : AEMeasurable (fun b => u (E.Y + E.rev p b)) (E.μ.restrict (E.exec z)) :=
      (hc.mono (exec_sub hz)).aemeasurable (exec_meas z)
    exact (Real.measurable_exp.comp_aemeasurable
      ((h1.add E.W_meas.aemeasurable).const_mul κ)).aestronglyMeasurable
  have hbd : ∀ b ∈ E.exec z, ‖E.weight κ u p b‖ ≤ Real.exp (κ * (B + E.M)) := fun b hb => by
    have hb' := exec_sub hz hb
    unfold weight
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hκ)
    · exact (le_abs_self _).trans (hB b hb')
    · exact (le_abs_self _).trans (E.W_bdd b hb')
  have hi : Integrable (E.weight κ u p) (E.μ.restrict (E.exec z)) :=
    Integrable.of_bound hm _ ((ae_restrict_iff' (exec_meas z)).2 (Eventually.of_forall hbd))
  refine ⟨hi, ?_, fun hpos => ?_⟩
  · refine hi.bdd_mul (c := |E.l| + |E.l + E.D|) E.q_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (exec_meas z)]
    refine Eventually.of_forall fun b hb => ?_
    have := E.q_mem b (exec_sub hz hb)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le E.l, abs_nonneg (E.l + E.D), this.1]
    · linarith [le_abs_self (E.l + E.D), abs_nonneg E.l, this.2]
  · have h0 : ∀ b, 0 ≤ E.weight κ u p b := fun b => (Real.exp_pos _).le
    rw [integral_pos_iff_support_of_nonneg h0 hi]
    have : Function.support (E.weight κ u p) = univ := by
      ext b; simp [weight, (Real.exp_pos _).ne']
    rw [this, Measure.restrict_apply_univ]
    exact hpos

/-- Revenue changes between two final debt levels in `[c, d]` are bounded by the bid changes there. -/
lemma rev_diff (hp : E.Admissible p) (hp' : E.Admissible p') {c d x y : ℝ}
    (hc : c ∈ Icc E.lo E.hi) (hd : d ∈ Icc E.lo E.hi) (hx : x ∈ Icc c d) (hy : y ∈ Icc c d) :
    (E.rev p' y - E.rev p y) - (E.rev p' x - E.rev p x) ≤ ∫ z in c..d, |p' z - p z| := by
  have hcd : c ≤ d := hx.1.trans hx.2
  have hx' : x ∈ Icc E.lo E.hi := ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩
  have hy' : y ∈ Icc E.lo E.hi := ⟨hc.1.trans hy.1, hy.2.trans hd.2⟩
  have e1 : (E.rev p' y - E.rev p y) - (E.rev p' x - E.rev p x) = ∫ z in x..y, (p' z - p z) := by
    unfold rev
    rw [intervalIntegral.integral_sub (ii hp'.integrable hx' hy') (ii hp.integrable hx' hy')]
    have h1 := intervalIntegral.integral_interval_sub_left (ii hp'.integrable a_mem hy')
      (ii hp'.integrable a_mem hx')
    have h2 := intervalIntegral.integral_interval_sub_left (ii hp.integrable a_mem hy')
      (ii hp.integrable a_mem hx')
    linarith
  have hie : IntegrableOn (fun z => |p' z - p z|) (Icc E.lo E.hi) volume :=
    (hp'.integrable.sub hp.integrable).abs
  rw [e1]
  refine (le_abs_self _).trans ?_
  have h1 : |∫ z in x..y, (p' z - p z)| ≤ |(∫ z in x..y, |p' z - p z|)| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_abs_integral_norm (f := fun z => p' z - p z) (a := x) (b := y)
        (μ := volume)
  have h2 : |(∫ z in x..y, |p' z - p z|)| ≤ |(∫ z in c..d, |p' z - p z|)| := by
    refine intervalIntegral.abs_integral_mono_interval ?_
      (Eventually.of_forall fun z => abs_nonneg _) (ii hie hc hd)
    rw [uIoc_of_le hcd]
    intro z hz
    rw [uIoc, mem_Ioc] at hz
    exact ⟨(le_min hx.1 hy.1).trans_lt hz.1, hz.2.trans (max_le hx.2 hy.2)⟩
  have h3 : 0 ≤ ∫ z in c..d, |p' z - p z| :=
    intervalIntegral.integral_nonneg hcd fun z _ => abs_nonneg _
  rw [abs_of_nonneg h3] at h2
  exact h1.trans h2

/-- What lies beyond unit `z`: the bid changes that can matter for the tail of `z`. -/
noncomputable def beyond (E : Auction) (e : ℝ → ℝ) (z : ℝ) : ℝ :=
  if E.a ≤ z then ∫ t in z..E.hi, e t else ∫ t in E.lo..z, e t

/-- Break-even bid for unit `z` when the final debt follows the logit law induced by `p`. -/
noncomputable def resp (E : Auction) (κ : ℝ) (u p : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ b in E.exec z, E.q b * E.weight κ u p b ∂E.μ) / ∫ b in E.exec z, E.weight κ u p b ∂E.μ

/-- The basic estimate: how far two break-even bids for unit `z` can be apart. -/
lemma resp_diff (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hp : E.Admissible p) (hp' : E.Admissible p') {z : ℝ} (hz : z ∈ Icc E.lo E.hi)
    (hpos : 0 < E.μ (E.exec z)) :
    |E.resp κ u p' z - E.resp κ u p z| ≤ κ * m * E.D / 4 * E.beyond (fun t => |p' t - p t|) z
      + κ * h * E.D / 4 * ∫ t in E.lo..E.hi, |p' t - p t| := by
  have hcu : ContinuousOn u C := hu.nearLinear.continuousOn hh
  obtain ⟨i1, i2, i3⟩ := weight_facts hp hcu (hC p hp) hz hκ
  obtain ⟨j1, j2, j3⟩ := weight_facts hp' hcu (hC p' hp') hz hκ
  have hI := i3 hpos
  have hJ := j3 hpos
  set S := ∫ t in E.lo..E.hi, |p' t - p t| with hS
  set B := E.beyond (fun t => |p' t - p t|) z with hB
  set r : ℝ → ℝ := fun b => E.rev p' b - E.rev p b with hr
  have mlo : E.lo ∈ Icc E.lo E.hi := ⟨le_rfl, E.hlo.trans E.hhi⟩
  have mhi : E.hi ∈ Icc E.lo E.hi := ⟨E.hlo.trans E.hhi, le_rfl⟩
  have rS : ∀ b ∈ Icc E.lo E.hi, ∀ b' ∈ Icc E.lo E.hi, r b - r b' ≤ S := fun b hb b' hb' =>
    rev_diff hp hp' mlo mhi hb' hb
  have ra : r E.a = 0 := by simp [hr, rev]
  have rB : ∀ b ∈ E.exec z, ∀ b' ∈ E.exec z, r b - r b' ≤ B := by
    intro b hb b' hb'
    simp only [hB, beyond]
    unfold exec at hb hb'
    split_ifs at hb hb' ⊢
    · exact rev_diff hp hp' hz mhi hb' hb
    · exact rev_diff hp hp' mlo hz hb' hb
  -- change of utility at a final debt level
  have key : ∀ b ∈ Icc E.lo E.hi, m * r b + min 0 (h * r b)
      ≤ u (E.Y + E.rev p' b) - u (E.Y + E.rev p b) ∧
        u (E.Y + E.rev p' b) - u (E.Y + E.rev p b) ≤ m * r b + max 0 (h * r b) := by
    intro b hb
    have e : E.Y + E.rev p' b - (E.Y + E.rev p b) = r b := by simp only [hr]; ring
    rcases le_total (E.Y + E.rev p b) (E.Y + E.rev p' b) with hle | hle
    · have hρ : 0 ≤ r b := by rw [← e]; linarith
      have := hu _ (hC p hp b hb) _ (hC p' hp' b hb) hle
      rw [e] at this
      rw [min_eq_left (mul_nonneg hh hρ), max_eq_right (mul_nonneg hh hρ)]
      constructor <;> nlinarith [this.1, this.2]
    · have hρ : r b ≤ 0 := by rw [← e]; linarith
      have := hu _ (hC p' hp' b hb) _ (hC p hp b hb) hle
      have e' : E.Y + E.rev p b - (E.Y + E.rev p' b) = -r b := by rw [← e]; ring
      rw [e'] at this
      rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh hρ),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh hρ)]
      constructor <;> nlinarith [this.1, this.2]
  set ψ : ℝ → ℝ := fun b => κ * (u (E.Y + E.rev p' b) - u (E.Y + E.rev p b)) with hψ
  set ω := κ * (m * B + h * S) with hω
  have osc : ∀ b ∈ E.exec z, ∀ b' ∈ E.exec z, ψ b - ψ b' ≤ ω := by
    intro b hb b' hb'
    have mb := exec_sub hz hb
    have mb' := exec_sub hz hb'
    have k1 := (key b mb).2
    have k2 := (key b' mb').1
    have b1 := rB b hb b' hb'
    have b2 := rS b mb b' mb'
    have b3 := rS b mb E.a a_mem
    have b4 := rS E.a a_mem b' mb'
    rw [ra] at b3 b4
    have hS0 : 0 ≤ S := by have := rS b mb b mb; simpa using this
    have k3 : max 0 (h * r b) - min 0 (h * r b') ≤ h * S := by
      rcases le_total 0 (r b) with h1 | h1 <;> rcases le_total 0 (r b') with h2 | h2
      · rw [max_eq_right (mul_nonneg hh h1), min_eq_left (mul_nonneg hh h2)]; nlinarith
      · rw [max_eq_right (mul_nonneg hh h1), min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh h2)]
        nlinarith
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh h1), min_eq_left (mul_nonneg hh h2)]
        nlinarith
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh h1),
          min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh h2)]
        nlinarith
    have k4 := mul_le_mul_of_nonneg_left b1 hm
    simp only [hψ, hω]
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ
  have hne : (E.exec z).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨b0, hb0⟩ := hne
  have hω0 : 0 ≤ ω := by simpa using osc b0 hb0 b0 hb0
  have hbdd : BddBelow (ψ '' E.exec z) := by
    refine ⟨ψ b0 - ω, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    linarith [osc b0 hb0 b hb]
  set α := sInf (ψ '' E.exec z) with hα
  have hα1 : ∀ b ∈ E.exec z, α ≤ ψ b := fun b hb => csInf_le hbdd ⟨b, hb, rfl⟩
  have hα2 : ∀ b ∈ E.exec z, ψ b ≤ α + ω := fun b hb => by
    have : ψ b - ω ≤ α := le_csInf ⟨_, b0, hb0, rfl⟩ (by
      rintro _ ⟨b', hb', rfl⟩; linarith [osc b hb b' hb'])
    linarith
  have hww : ∀ b, E.weight κ u p' b = Real.exp (ψ b) * E.weight κ u p b := fun b => by
    unfold weight; rw [← Real.exp_add]; congr 1; simp only [hψ]; ring
  have hms := mean_shift (l := E.l) (D := E.D) (α := α) hω0 i1 j1 i2 j2 hI hJ
    (Eventually.of_forall fun b => (Real.exp_pos _).le)
    ((ae_restrict_iff' (exec_meas z)).2 (Eventually.of_forall fun b hb => E.q_mem b (exec_sub hz hb)))
    ((ae_restrict_iff' (exec_meas z)).2 (Eventually.of_forall fun b hb => by
      rw [hww]
      have hw0 : 0 ≤ E.weight κ u p b := (Real.exp_pos _).le
      exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hα1 b hb)) hw0,
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hα2 b hb)) hw0⟩))
  refine (show |E.resp κ u p' z - E.resp κ u p z| ≤ _ from hms).trans (le_of_eq ?_)
  simp only [hω]; ring

/-- In equilibrium the bid is the break-even bid. -/
lemma IsEq.eq_resp (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hp : E.IsEq κ u p) {z : ℝ} (hz : z ∈ Icc E.lo E.hi) (hpos : 0 < E.μ (E.exec z)) :
    p z = E.resp κ u p z := by
  obtain ⟨_, _, i3⟩ := weight_facts hp.1 (hu.nearLinear.continuousOn hh) (hC p hp.1) hz hκ
  unfold resp
  rw [← hp.2 z hz, mul_div_assoc, div_self (i3 hpos).ne', mul_one]

lemma bid_diff (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hp : E.IsEq κ u p) (hp' : E.IsEq κ u p') {z : ℝ} (hz : z ∈ Icc E.lo E.hi)
    (hpos : 0 < E.μ (E.exec z)) :
    |p' z - p z| ≤ κ * m * E.D / 4 * E.beyond (fun t => |p' t - p t|) z
      + κ * h * E.D / 4 * ∫ t in E.lo..E.hi, |p' t - p t| := by
  have := resp_diff hκ hm hh hu hC hp.1 hp'.1 hz hpos
  rwa [← hp.eq_resp hκ hh hu hC hz hpos, ← hp'.eq_resp hκ hh hu hC hz hpos] at this

/-- **At most one equilibrium with continuous debt.** Marginal utility between `m` and `m + h` on the
consumption set. Two equilibrium bid schedules raise the same revenue at every final debt level (so
they induce the same choice law) and agree on every unit that is traded with positive
probability. -/
theorem atMostOne (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hsmall : κ * h * E.D / 4 * gronwallBound 0 (κ * m * E.D / 4) 1 (E.hi - E.lo) < 1)
    (hp : E.IsEq κ u p) (hp' : E.IsEq κ u p') :
    (∀ b ∈ Icc E.lo E.hi, E.rev p' b = E.rev p b) ∧
      ∀ z ∈ Icc E.lo E.hi, 0 < E.μ (E.exec z) → p' z = p z := by
  set e : ℝ → ℝ := fun t => |p' t - p t| with he
  have hie : IntegrableOn e (Icc E.lo E.hi) volume :=
    (hp'.1.integrable.sub hp.1.integrable).abs
  have hle := E.hlo.trans E.hhi
  have mlo : E.lo ∈ Icc E.lo E.hi := ⟨le_rfl, hle⟩
  have mhi : E.hi ∈ Icc E.lo E.hi := ⟨hle, le_rfl⟩
  have hD : 0 ≤ E.D := by have := E.q_mem _ mlo; linarith
  set S := ∫ t in E.lo..E.hi, e t with hS
  set A := κ * m * E.D / 4 with hA
  set c := κ * h * E.D / 4 * S with hc
  have hA0 : 0 ≤ A := by positivity
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg hle fun _ _ => abs_nonneg _
  -- the issuance side
  have right : ∫ t in E.a..E.hi, e t ≤ gronwallBound 0 A c (E.hi - E.a) := by
    have h1 := integral_gronwall (e := fun s => e (E.hi - s)) (T := E.hi - E.a) (A := A) (c := c)
      (sub_nonneg.2 E.hhi) hA0 (fun _ _ => abs_nonneg _) ?_ ?_
    · rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at h1
      exact h1
    · have := (ii hie mhi a_mem).comp_sub_left E.hi
      simpa using this
    · intro t ht
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      have hz : E.hi - t ∈ Icc E.lo E.hi := ⟨by linarith [ht.2, E.hlo], by linarith [ht.1]⟩
      have ha : E.a ≤ E.hi - t := by linarith [ht.2]
      have := bid_diff hκ hm hh hu hC hp hp' hz (by
        unfold exec; rw [ite_eq_left ha]; exact E.up_pos _ ⟨ha, by linarith [ht.1]⟩)
      unfold beyond at this
      rw [ite_eq_left ha] at this
      exact this
  have left : ∫ t in E.lo..E.a, e t ≤ gronwallBound 0 A c (E.a - E.lo) := by
    have h1 := integral_gronwall (e := fun s => e (E.lo + s)) (T := E.a - E.lo) (A := A) (c := c)
      (sub_nonneg.2 E.hlo) hA0 (fun _ _ => abs_nonneg _) ?_ ?_
    · rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel] at h1
      exact h1
    · have := (ii hie mlo a_mem).comp_add_left E.lo
      simpa using this
    · intro t ht
      rw [intervalIntegral.integral_comp_add_left, add_zero]
      have hz : E.lo + t ∈ Icc E.lo E.hi := ⟨by linarith [ht.1], by linarith [ht.2, E.hhi]⟩
      have ha : ¬ E.a ≤ E.lo + t := by push Not; linarith [ht.2]
      have := bid_diff hκ hm hh hu hC hp hp' hz (by
        unfold exec; rw [ite_eq_right ha]
        exact E.dn_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      unfold beyond at this
      rw [ite_eq_right ha] at this
      exact this
  have hsum : S = (∫ t in E.lo..E.a, e t) + ∫ t in E.a..E.hi, e t :=
    (intervalIntegral.integral_add_adjacent_intervals (ii hie mlo a_mem) (ii hie a_mem mhi)).symm
  have hc0 : 0 ≤ c := by positivity
  have hG := gronwallBound_add_le hA0 (sub_nonneg.2 E.hlo) (sub_nonneg.2 E.hhi)
  rw [show E.a - E.lo + (E.hi - E.a) = E.hi - E.lo by ring] at hG
  rw [gronwallBound_scale] at left right
  have h1 : S ≤ c * gronwallBound 0 A 1 (E.hi - E.lo) := by
    have := mul_le_mul_of_nonneg_left hG hc0
    linarith
  have hSz : S = 0 := by
    have h2 : c * gronwallBound 0 A 1 (E.hi - E.lo)
        = S * (κ * h * E.D / 4 * gronwallBound 0 A 1 (E.hi - E.lo)) := by rw [hc]; ring
    rw [h2] at h1
    nlinarith
  have hrev : ∀ b ∈ Icc E.lo E.hi, E.rev p' b = E.rev p b := by
    intro b hb
    have h2 := rev_diff hp.1 hp'.1 mlo mhi (a_mem (E := E)) hb
    have h3 := rev_diff hp.1 hp'.1 mlo mhi hb (a_mem (E := E))
    have h4 : ∀ f, E.rev f E.a = 0 := fun f => by simp [rev]
    rw [h4, h4] at h2 h3
    change _ ≤ S at h2
    change _ ≤ S at h3
    linarith
  refine ⟨hrev, fun z hz hpos => ?_⟩
  have hcu : ContinuousOn u C := hu.nearLinear.continuousOn hh
  obtain ⟨_, _, i3⟩ := weight_facts hp.1 hcu (hC p hp.1) hz hκ
  have hI := i3 hpos
  have hw : ∀ b ∈ E.exec z, E.weight κ u p' b = E.weight κ u p b := fun b hb => by
    unfold weight; rw [hrev b (exec_sub hz hb)]
  have e1 := hp.2 z hz
  have e2 := hp'.2 z hz
  have t1 : ∫ b in E.exec z, E.weight κ u p' b ∂E.μ = ∫ b in E.exec z, E.weight κ u p b ∂E.μ :=
    setIntegral_congr_fun (exec_meas z) hw
  have t2 : ∫ b in E.exec z, E.q b * E.weight κ u p' b ∂E.μ
      = ∫ b in E.exec z, E.q b * E.weight κ u p b ∂E.μ :=
    setIntegral_congr_fun (exec_meas z) fun b hb => by simp only [hw b hb]
  rw [t1, t2, ← e1] at e2
  exact mul_right_cancel₀ hI.ne' e2

/-- The same with the explicit condition `h (exp (κ m D (hi - lo) / 4) - 1) < m`. -/
theorem atMostOne_exp (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hsmall : h * (Real.exp (κ * m * E.D * (E.hi - E.lo) / 4) - 1) < m)
    (hp : E.IsEq κ u p) (hp' : E.IsEq κ u p') :
    (∀ b ∈ Icc E.lo E.hi, E.rev p' b = E.rev p b) ∧
      ∀ z ∈ Icc E.lo E.hi, 0 < E.μ (E.exec z) → p' z = p z := by
  refine atMostOne hκ hm.le hh hu hC ?_ hp hp'
  have hD : 0 ≤ E.D := by
    have := E.q_mem _ (⟨le_rfl, E.hlo.trans E.hhi⟩ : E.lo ∈ Icc E.lo E.hi); linarith
  unfold gronwallBound
  split_ifs with h0
  · have : κ * E.D = 0 := by
      have h1 : m * (κ * E.D) = 0 := by linarith
      exact (mul_eq_zero.1 h1).resolve_left hm.ne'
    rw [show κ * h * E.D / 4 = h / 4 * (κ * E.D) by ring, this]; norm_num
  · have hA : 0 < κ * m * E.D / 4 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hκD : κ * E.D ≠ 0 := by
      intro h1; apply h0; rw [show κ * m * E.D / 4 = m / 4 * (κ * E.D) by ring, h1, mul_zero]
    have hκ0 : κ ≠ 0 := left_ne_zero_of_mul hκD
    have hD0 : E.D ≠ 0 := right_ne_zero_of_mul hκD
    have e1 : κ * h * E.D / 4 * (0 * Real.exp (κ * m * E.D / 4 * (E.hi - E.lo))
        + 1 / (κ * m * E.D / 4) * (Real.exp (κ * m * E.D / 4 * (E.hi - E.lo)) - 1))
        = h * (Real.exp (κ * m * E.D * (E.hi - E.lo) / 4) - 1) / m := by
      rw [show κ * m * E.D / 4 * (E.hi - E.lo) = κ * m * E.D * (E.hi - E.lo) / 4 by ring]
      field_simp
      ring
    rw [e1, div_lt_one hm]
    exact hsmall

/-! ### Existence -/

/-- The best-response map on bid schedules; bids that are never executed are set to `l`. -/
noncomputable def step (E : Auction) (κ : ℝ) (u p : ℝ → ℝ) (z : ℝ) : ℝ :=
  E.l + (∫ b in E.exec z, (E.q b - E.l) * E.weight κ u p b ∂E.μ)
    / ∫ b in E.exec z, E.weight κ u p b ∂E.μ

lemma measurable_tail {f : ℝ → ℝ} (hf : ∀ b ∈ Icc E.lo E.hi, 0 ≤ f b)
    (hi : IntegrableOn f (Icc E.lo E.hi) E.μ) : Measurable fun z => ∫ b in E.exec z, f b ∂E.μ := by
  set g : ℝ → ℝ := (Icc E.lo E.hi).indicator f with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => indicator_nonneg hf b
  have hgi : Integrable g E.μ := (integrable_indicator_iff measurableSet_Icc).2 hi
  have e : (fun z => ∫ b in E.exec z, f b ∂E.μ)
      = fun z => if z ∈ Ici E.a then ∫ b in Icc z E.hi, g b ∂E.μ else ∫ b in Icc E.lo z, g b ∂E.μ := by
    funext z
    have h1 : ∫ b in E.exec z, f b ∂E.μ = ∫ b in E.exec z, g b ∂E.μ :=
      setIntegral_congr_fun (exec_meas z) fun b hb => (indicator_of_mem (exec_sub' z hb) f).symm
    rw [h1]
    unfold exec
    by_cases h : E.a ≤ z
    · rw [ite_eq_left h, ite_eq_left (mem_Ici.2 h)]
    · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
  rw [e]
  refine Measurable.ite measurableSet_Ici ?_ ?_
  · refine Antitone.measurable fun x y hxy => ?_
    exact setIntegral_mono_set hgi.integrableOn (Eventually.of_forall hg0)
      (Eventually.of_forall fun b hb => Icc_subset_Icc hxy le_rfl hb)
  · refine Monotone.measurable fun x y hxy => ?_
    exact setIntegral_mono_set hgi.integrableOn (Eventually.of_forall hg0)
      (Eventually.of_forall fun b hb => Icc_subset_Icc le_rfl hxy hb)

lemma D_nonneg (E : Auction) : 0 ≤ E.D := by
  have := E.q_mem _ (a_mem (E := E)); linarith

/-- integrability of the weights on the whole debt interval -/
lemma weight_integrableOn (hp : E.Admissible p) (hu : ContinuousOn u C)
    (hC : ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C) (hκ : 0 ≤ κ) :
    IntegrableOn (E.weight κ u p) (Icc E.lo E.hi) E.μ ∧
      IntegrableOn (fun b => (E.q b - E.l) * E.weight κ u p b) (Icc E.lo E.hi) E.μ := by
  have := E.fin
  have hc : ContinuousOn (fun b => u (E.Y + E.rev p b)) (Icc E.lo E.hi) :=
    hu.comp (continuousOn_const.add (continuousOn_rev hp)) hC
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (E.weight κ u p) (E.μ.restrict (Icc E.lo E.hi)) :=
    (Real.measurable_exp.comp_aemeasurable (((hc.aemeasurable measurableSet_Icc).add
      E.W_meas.aemeasurable).const_mul κ)).aestronglyMeasurable
  have hi : IntegrableOn (E.weight κ u p) (Icc E.lo E.hi) E.μ := by
    refine Integrable.of_bound hm (Real.exp (κ * (B + E.M)))
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => ?_))
    unfold weight
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add
      ((le_abs_self _).trans (hB b hb)) ((le_abs_self _).trans (E.W_bdd b hb))) hκ)
  refine ⟨hi, hi.bdd_mul (c := E.D) (E.q_meas.sub_const _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun b hb => ?_))⟩
  have := E.q_mem b hb
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2, E.D_nonneg]

lemma step_admissible (hp : E.Admissible p) (hu : ContinuousOn u C)
    (hC : ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C) (hκ : 0 ≤ κ) :
    E.Admissible (E.step κ u p) := by
  obtain ⟨i1, i2⟩ := weight_integrableOn hp hu hC hκ
  have w0 : ∀ b, 0 ≤ E.weight κ u p b := fun b => (Real.exp_pos _).le
  have h0 : ∀ b ∈ Icc E.lo E.hi, 0 ≤ (E.q b - E.l) * E.weight κ u p b := fun b hb =>
    mul_nonneg (sub_nonneg.2 (E.q_mem b hb).1) (w0 b)
  refine ⟨((measurable_tail h0 i2).div (measurable_tail (fun b _ => w0 b) i1)).const_add _,
    fun z _ => ?_⟩
  have j1 := i1.mono_set (exec_sub' z)
  have j2 := i2.mono_set (exec_sub' z)
  have a1 : 0 ≤ ∫ b in E.exec z, E.weight κ u p b ∂E.μ := integral_nonneg w0
  have a2 : 0 ≤ ∫ b in E.exec z, (E.q b - E.l) * E.weight κ u p b ∂E.μ :=
    setIntegral_nonneg (exec_meas z) fun b hb => h0 b (exec_sub' z hb)
  have a3 : ∫ b in E.exec z, (E.q b - E.l) * E.weight κ u p b ∂E.μ
      ≤ E.D * ∫ b in E.exec z, E.weight κ u p b ∂E.μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on j2 (j1.const_mul _) (exec_meas z) fun b hb => ?_
    exact mul_le_mul_of_nonneg_right (by linarith [(E.q_mem b (exec_sub' z hb)).2]) (w0 b)
  unfold step
  constructor
  · linarith [div_nonneg a2 a1]
  · linarith [div_le_of_le_mul₀ a1 E.D_nonneg a3]

/-- On units that can be traded, `step` is the break-even bid; elsewhere it is `l`. -/
lemma step_eq (hp : E.Admissible p) (hu : ContinuousOn u C)
    (hC : ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C) (hκ : 0 ≤ κ) (z : ℝ) :
    (0 < E.μ (E.exec z) → E.step κ u p z = E.resp κ u p z) ∧
      (E.μ (E.exec z) = 0 → E.step κ u p z = E.l) := by
  obtain ⟨i1, i2⟩ := weight_integrableOn hp hu hC hκ
  have j1 := i1.mono_set (exec_sub' z)
  have j2 := i2.mono_set (exec_sub' z)
  refine ⟨fun hpos => ?_, fun h0 => ?_⟩
  · have hz : z ∈ Icc E.lo E.hi := by
      obtain ⟨b, hb⟩ := nonempty_of_measure_ne_zero hpos.ne'
      unfold exec at hb
      split_ifs at hb with h
      · exact ⟨E.hlo.trans h, hb.1.trans hb.2⟩
      · exact ⟨hb.1.trans hb.2, (not_le.1 h).le.trans E.hhi⟩
    obtain ⟨_, _, i3⟩ := weight_facts hp hu hC hz hκ
    have hI := i3 hpos
    have e : ∫ b in E.exec z, E.q b * E.weight κ u p b ∂E.μ
        = ∫ b in E.exec z, (E.q b - E.l) * E.weight κ u p b ∂E.μ
          + E.l * ∫ b in E.exec z, E.weight κ u p b ∂E.μ := by
      rw [← integral_const_mul, ← integral_add j2 (j1.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun b => by ring)
    unfold step resp
    rw [e]; field_simp; ring
  · unfold step
    rw [Measure.restrict_eq_zero.2 h0]; simp

lemma step_diff (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hp : E.Admissible p) (hp' : E.Admissible p') {z : ℝ} (hz : z ∈ Icc E.lo E.hi) :
    |E.step κ u p' z - E.step κ u p z| ≤
      κ * m * E.D / 4 * E.beyond (fun t => |p' t - p t|) z
        + κ * h * E.D / 4 * ∫ t in E.lo..E.hi, |p' t - p t| := by
  have hcu := hu.nearLinear.continuousOn hh
  have s1 := step_eq hp hcu (hC p hp) hκ z
  have s2 := step_eq hp' hcu (hC p' hp') hκ z
  rcases eq_or_ne (E.μ (E.exec z)) 0 with h0 | h0
  · rw [s1.2 h0, s2.2 h0, sub_self, abs_zero]
    have := E.D_nonneg
    have b0 : 0 ≤ E.beyond (fun t => |p' t - p t|) z := by
      unfold beyond; split_ifs
      · exact intervalIntegral.integral_nonneg hz.2 fun _ _ => abs_nonneg _
      · exact intervalIntegral.integral_nonneg hz.1 fun _ _ => abs_nonneg _
    have b1 : 0 ≤ ∫ t in E.lo..E.hi, |p' t - p t| :=
      intervalIntegral.integral_nonneg (E.hlo.trans E.hhi) fun _ _ => abs_nonneg _
    positivity
  · have hpos := pos_iff_ne_zero.2 h0
    rw [s1.1 hpos, s2.1 hpos]
    exact resp_diff hκ hm hh hu hC hp hp' hz hpos

/-- weight function for the sup-type norm in the existence proof -/
noncomputable def phi (E : Auction) (r z : ℝ) : ℝ :=
  if E.a ≤ z then Real.exp (r * (E.hi - z)) else Real.exp (r * (z - E.lo))

lemma one_le_phi {r z : ℝ} (hr : 0 ≤ r) (hz : z ∈ Icc E.lo E.hi) : 1 ≤ E.phi r z := by
  unfold phi; split_ifs
  · exact Real.one_le_exp (mul_nonneg hr (sub_nonneg.2 hz.2))
  · exact Real.one_le_exp (mul_nonneg hr (sub_nonneg.2 hz.1))

lemma phi_le {r z : ℝ} (hr : 0 ≤ r) (hz : z ∈ Icc E.lo E.hi) :
    E.phi r z ≤ Real.exp (r * (E.hi - E.lo)) := by
  unfold phi; split_ifs
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hr)
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hr)

lemma integral_exp_right {r x y : ℝ} (hr : 0 < r) :
    ∫ t in x..y, Real.exp (r * (y - t)) = (Real.exp (r * (y - x)) - 1) / r := by
  have h : ∀ t ∈ uIcc x y, HasDerivAt (fun t => -(Real.exp (r * (y - t)) / r))
      (Real.exp (r * (y - t))) t := fun t _ => by
    refine (((((hasDerivAt_id' t).const_sub y).const_mul r).exp).div_const r).fun_neg.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

lemma integral_exp_left {r x y : ℝ} (hr : 0 < r) :
    ∫ t in x..y, Real.exp (r * (t - x)) = (Real.exp (r * (y - x)) - 1) / r := by
  have h : ∀ t ∈ uIcc x y, HasDerivAt (fun t => Real.exp (r * (t - x)) / r)
      (Real.exp (r * (t - x))) t := fun t _ => by
    refine ((((hasDerivAt_id' t).sub_const x).const_mul r).exp.div_const r).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

/-- One step of the best-response map contracts the weighted sup norm. -/
lemma step_contracts {r ρ K : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C) (hr : 0 < r) (hK : 0 ≤ K)
    (h1 : κ * m * E.D / 4 / r ≤ ρ)
    (h2 : κ * h * E.D / 4 * ((Real.exp (r * (E.hi - E.lo)) - 1) / r) ≤ ρ)
    (hp : E.Admissible p) (hp' : E.Admissible p')
    (hb : ∀ t ∈ Icc E.lo E.hi, |p' t - p t| ≤ K * E.phi r t) {z : ℝ} (hz : z ∈ Icc E.lo E.hi) :
    |E.step κ u p' z - E.step κ u p z| ≤ K * ρ * E.phi r z := by
  have hD := E.D_nonneg
  have hle := E.hlo.trans E.hhi
  have mlo : E.lo ∈ Icc E.lo E.hi := ⟨le_rfl, hle⟩
  have mhi : E.hi ∈ Icc E.lo E.hi := ⟨hle, le_rfl⟩
  have hie : IntegrableOn (fun t => |p' t - p t|) (Icc E.lo E.hi) volume :=
    (hp'.integrable.sub hp.integrable).abs
  have right : ∀ x, E.a ≤ x → x ≤ E.hi →
      ∫ t in x..E.hi, |p' t - p t| ≤ K * ((Real.exp (r * (E.hi - x)) - 1) / r) := by
    intro x hx hx'
    rw [← integral_exp_right hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx' (ii hie ⟨E.hlo.trans hx, hx'⟩ mhi)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have := hb t ⟨(E.hlo.trans hx).trans ht.1.le, ht.2.le⟩
    unfold phi at this
    rwa [ite_eq_left (hx.trans ht.1.le)] at this
  have left : ∀ x, E.lo ≤ x → x ≤ E.a →
      ∫ t in E.lo..x, |p' t - p t| ≤ K * ((Real.exp (r * (x - E.lo)) - 1) / r) := by
    intro x hx hx'
    rw [← integral_exp_left hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx (ii hie mlo ⟨hx, hx'.trans E.hhi⟩)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have := hb t ⟨ht.1.le, (ht.2.le.trans hx').trans E.hhi⟩
    unfold phi at this
    rwa [ite_eq_right (not_le.2 (ht.2.trans_le hx'))] at this
  have hφ := one_le_phi (E := E) hr.le hz
  have hB : E.beyond (fun t => |p' t - p t|) z ≤ K * ((E.phi r z - 1) / r) := by
    unfold beyond phi
    split_ifs with ha
    · exact right z ha hz.2
    · exact left z hz.1 (not_le.1 ha).le
  have hS : ∫ t in E.lo..E.hi, |p' t - p t| ≤ K * ((Real.exp (r * (E.hi - E.lo)) - 1) / r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii hie mlo a_mem) (ii hie a_mem mhi)]
    refine (add_le_add (left E.a E.hlo le_rfl) (right E.a le_rfl E.hhi)).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    have e1 : Real.exp (r * (E.hi - E.lo))
        = Real.exp (r * (E.a - E.lo)) * Real.exp (r * (E.hi - E.a)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 := Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.2 E.hlo))
    have e3 := Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.2 E.hhi))
    rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 e3)]
  refine (step_diff hκ hm hh hu hC hp hp' hz).trans ?_
  have hA0 : 0 ≤ κ * m * E.D / 4 := by positivity
  have hB0 : 0 ≤ κ * h * E.D / 4 := by positivity
  have t1 := mul_le_mul_of_nonneg_left hB hA0
  have t2 := mul_le_mul_of_nonneg_left hS hB0
  have t3 : κ * m * E.D / 4 * (K * ((E.phi r z - 1) / r))
      = K * (E.phi r z - 1) * (κ * m * E.D / 4 / r) := by ring
  have t4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK (sub_nonneg.2 hφ))
  have t5 := mul_le_mul_of_nonneg_left h2 hK
  nlinarith

/-- **Existence and uniqueness with continuous debt.** Marginal utility between `m > 0` and `m + h`
on the consumption set and `h (exp (κ m D (hi - lo) / 4) - 1) < m`. -/
theorem exists_unique (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hC : ∀ p, E.Admissible p → ∀ b ∈ Icc E.lo E.hi, E.Y + E.rev p b ∈ C)
    (hsmall : h * (Real.exp (κ * m * E.D * (E.hi - E.lo) / 4) - 1) < m) :
    ∃ p, E.IsEq κ u p ∧ ∀ p', E.IsEq κ u p' →
      (∀ b ∈ Icc E.lo E.hi, E.rev p' b = E.rev p b) ∧
        ∀ z ∈ Icc E.lo E.hi, 0 < E.μ (E.exec z) → p' z = p z := by
  suffices hex : ∃ p, E.IsEq κ u p by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, hp, fun p' hp' => atMostOne_exp hκ hm hh hu hC hsmall hp hp'⟩
  have hD := E.D_nonneg
  have hL : 0 ≤ E.hi - E.lo := sub_nonneg.2 (E.hlo.trans E.hhi)
  have hcu := hu.nearLinear.continuousOn hh
  set A := κ * m * E.D / 4 with hA
  have hA0 : 0 ≤ A := by positivity
  -- a rate slightly above `A`
  obtain ⟨r, hrA, hr⟩ : ∃ r, A < r ∧ h * (Real.exp (r * (E.hi - E.lo)) - 1) < m := by
    have hc : ContinuousAt (fun r => h * (Real.exp (r * (E.hi - E.lo)) - 1)) A := by fun_prop
    have h0 : h * (Real.exp (A * (E.hi - E.lo)) - 1) < m := by
      rw [show A * (E.hi - E.lo) = κ * m * E.D * (E.hi - E.lo) / 4 by rw [hA]; ring]; exact hsmall
    have h1 := (hc.eventually (gt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Ioi A))
    obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  have hr0 : 0 < r := hA0.trans_lt hrA
  set G := (Real.exp (r * (E.hi - E.lo)) - 1) / r with hG
  have hG0 : 0 ≤ G :=
    div_nonneg (by linarith [Real.one_le_exp (mul_nonneg hr0.le hL)]) hr0.le
  have hBG : κ * h * E.D / 4 * G < 1 := by
    have e : κ * h * E.D / 4 * G * m = A / r * (h * (Real.exp (r * (E.hi - E.lo)) - 1)) := by
      rw [hG, hA]; ring
    have h1 : A / r ≤ 1 := (div_le_one hr0).2 hrA.le
    have h2 : 0 ≤ h * (Real.exp (r * (E.hi - E.lo)) - 1) :=
      mul_nonneg hh (by linarith [Real.one_le_exp (mul_nonneg hr0.le hL)])
    have h3 : κ * h * E.D / 4 * G * m < 1 * m := by
      rw [e]; nlinarith [mul_le_mul_of_nonneg_right h1 h2]
    exact lt_of_mul_lt_mul_right h3 hm.le
  set ρ := max (A / r) (κ * h * E.D / 4 * G) with hρ
  have hρ1 : ρ < 1 := max_lt ((div_lt_one hr0).2 hrA) hBG
  have hρ0 : 0 ≤ ρ := (div_nonneg hA0 hr0.le).trans (le_max_left _ _)
  -- the iteration
  set P : ℕ → ℝ → ℝ := fun n => (E.step κ u)^[n] (fun _ => E.l) with hP
  have hPs : ∀ n, P (n + 1) = E.step κ u (P n) := fun n => by
    simp only [hP]; rw [Function.iterate_succ_apply']
  have hPa : ∀ n, E.Admissible (P n) := by
    intro n
    induction n with
    | zero => exact ⟨measurable_const, fun z _ => ⟨le_rfl, by simp [hP]; exact hD⟩⟩
    | succ n ih => rw [hPs]; exact step_admissible ih hcu (hC _ ih) hκ
  have hstep : ∀ n, ∀ z ∈ Icc E.lo E.hi, |P (n + 1) z - P n z| ≤ E.D * ρ ^ n * E.phi r z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have h1 := (hPa 1).2 z hz
      have h2 := (hPa 0).2 z hz
      have h3 : |P (0 + 1) z - P 0 z| ≤ E.D := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [pow_zero, mul_one]
      nlinarith [one_le_phi (E := E) hr0.le hz]
    | succ n ih =>
      intro z hz
      have := step_contracts hκ hm.le hh hu hC hr0 (by positivity : 0 ≤ E.D * ρ ^ n)
        (le_max_left _ _) (le_max_right _ _) (hPa n) (hPa (n + 1)) ih hz
      rw [← hPs, ← hPs] at this
      rw [pow_succ, ← mul_assoc]
      exact this
  set Φ := Real.exp (r * (E.hi - E.lo)) with hΦ
  have hΦ0 : 0 < Φ := Real.exp_pos _
  have hout : ∀ z, z ∉ Icc E.lo E.hi → ∀ n, P n z = E.l := by
    intro z hz n
    cases n with
    | zero => rfl
    | succ n =>
      rw [hPs]
      refine (step_eq (hPa n) hcu (hC _ (hPa n)) hκ z).2 ?_
      have : E.exec z = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro b hb
        apply hz
        unfold exec at hb
        split_ifs at hb with ha
        · exact ⟨E.hlo.trans ha, hb.1.trans hb.2⟩
        · exact ⟨hb.1.trans hb.2, (not_le.1 ha).le.trans E.hhi⟩
      rw [this, measure_empty]
  have hgeo : ∀ z n, dist (P n z) (P (n + 1) z) ≤ E.D * Φ * ρ ^ n := by
    intro z n
    rw [dist_comm, Real.dist_eq]
    by_cases hz : z ∈ Icc E.lo E.hi
    · refine (hstep n z hz).trans ?_
      have := mul_le_mul_of_nonneg_left (phi_le (E := E) hr0.le hz) (by positivity : 0 ≤ E.D * ρ ^ n)
      linarith
    · rw [hout z hz, hout z hz, sub_self, abs_zero]; positivity
  have hlim : ∀ z, ∃ y, Tendsto (fun n => P n z) atTop (𝓝 y) := fun z =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ (E.D * Φ) hρ1 (hgeo z))
  choose p hp using hlim
  have hpa : E.Admissible p := by
    refine ⟨measurable_of_tendsto_metrizable (fun n => (hPa n).1) (tendsto_pi_nhds.2 hp),
      fun z hz => ⟨ge_of_tendsto' (hp z) fun n => ((hPa n).2 z hz).1,
        le_of_tendsto' (hp z) fun n => ((hPa n).2 z hz).2⟩⟩
  have hdist : ∀ n z, |p z - P n z| ≤ E.D * Φ * ρ ^ n / (1 - ρ) := fun n z => by
    have := dist_le_of_le_geometric_of_tendsto ρ (E.D * Φ) hρ1 (hgeo z) (hp z) n
    rwa [dist_comm, Real.dist_eq] at this
  have hfix : ∀ z ∈ Icc E.lo E.hi, E.step κ u p z = p z := by
    intro z hz
    refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 (hp z))
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : 0 ≤ 1 - ρ := by linarith
    have hb : ∀ n, dist (P (n + 1) z) (E.step κ u p z)
        ≤ E.D * Φ / (1 - ρ) * ρ * E.phi r z * ρ ^ n := by
      intro n
      rw [dist_comm, Real.dist_eq, hPs]
      have hK : 0 ≤ E.D * Φ * ρ ^ n / (1 - ρ) := by positivity
      have := step_contracts hκ hm.le hh hu hC hr0 hK (le_max_left _ _) (le_max_right _ _)
        (hPa n) hpa (fun t ht => (hdist n t).trans (by
          nlinarith [one_le_phi (E := E) hr0.le ht])) hz
      refine this.trans (le_of_eq ?_)
      ring
    refine squeeze_zero (fun n => dist_nonneg) hb ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul
      (E.D * Φ / (1 - ρ) * ρ * E.phi r z)
    rwa [mul_zero] at this
  refine ⟨p, hpa, fun z hz => ?_⟩
  have hs := step_eq hpa hcu (hC p hpa) hκ z
  rcases eq_or_ne (E.μ (E.exec z)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  · have hpos := pos_iff_ne_zero.2 h0
    obtain ⟨_, _, i3⟩ := weight_facts hpa hcu (hC p hpa) hz hκ
    rw [← hfix z hz, hs.1 hpos]
    unfold resp
    exact div_mul_cancel₀ _ (i3 hpos).ne'

end Auction

end OR01
