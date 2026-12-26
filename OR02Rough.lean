import OR02Static
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# O-R02, two debt levels: the density condition cannot be dropped

Independent shocks that are fifth powers of standard normal draws have a density that is not square
integrable near zero. The odds of two alternatives then have an infinite slope at equal values, and
one economy with two debt levels has three equilibria for every small positive CRRA coefficient.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OR02

open OR01

/-- The law of the fifth power of a standard normal variable. -/
noncomputable def rough : Measure ℝ := (gaussianReal 0 1).map fun x => x ^ 5

lemma continuous_fifth : Continuous fun x : ℝ => x ^ 5 := by fun_prop

lemma strictMono_fifth : StrictMono fun x : ℝ => x ^ 5 := (by decide : Odd 5).strictMono_pow

instance : IsProbabilityMeasure rough := by unfold rough; infer_instance

lemma rough_noAtoms (a : ℝ) : rough {a} = 0 := by
  have hn : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  unfold rough
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton a)]
  refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
  have h1 : x ^ 5 = a := hx
  have h2 : y ^ 5 = a := hy
  exact strictMono_fifth.injective (h1.trans h2.symm)

instance : rough.IsOpenPosMeasure := by
  have ho : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  refine ⟨fun U hU hne => ?_⟩
  unfold rough
  rw [Measure.map_apply (by fun_prop) hU.measurableSet]
  refine ((hU.preimage continuous_fifth).measure_pos _ ?_).ne'
  obtain ⟨y, hy⟩ := hne
  have hsurj : Function.Surjective fun x : ℝ => x ^ 5 :=
    continuous_fifth.surjective (tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num))
      ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num)).comp
        tendsto_neg_atBot_atTop)).congr fun x => by simp only [Function.comp_apply]; ring)
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, by rw [Set.mem_preimage]; simpa [hx] using hy⟩

/-- Lower bound for the standard normal probability of a short interval. -/
lemma gaussian_interval : ∃ m : ℝ, 0 < m ∧ ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
    m * (b - a) ≤ (gaussianReal 0 1).real (Set.Ioc a b) := by
  refine ⟨gaussianPDFReal 0 1 1, gaussianPDFReal_pos 0 1 1 one_ne_zero, fun a b ha hab hb => ?_⟩
  have hle : ∀ x ∈ Set.Ioc a b, gaussianPDF 0 1 1 ≤ gaussianPDF 0 1 x := by
    intro x hx
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    linarith
  have h1 : ENNReal.ofReal (gaussianPDFReal 0 1 1 * (b - a)) ≤ gaussianReal 0 1 (Set.Ioc a b) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 1), ← Real.volume_Ioc, ← setLIntegral_const]
    exact setLIntegral_mono (measurable_gaussianPDF 0 1) hle
  rw [measureReal_def]
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

lemma gapCdf_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a, ν {a} = 0) :
    gapCdf ν 0 = 1 / 2 := by
  have := gapCdf_add_neg ν hν 0
  rw [neg_zero] at this; linarith

/-- The distribution function of the difference rises like the power `2 / 5` at zero. -/
lemma rough_gap : ∃ k : ℝ, 0 < k ∧ ∀ r, 0 ≤ r → r ≤ 1 →
    1 / 2 + k * r ^ 2 ≤ gapCdf rough (2 * r ^ 5) ∧ gapCdf rough (-(2 * r ^ 5)) ≤ 1 / 2 - k * r ^ 2 := by
  obtain ⟨m, hm, hI⟩ := gaussian_interval
  refine ⟨m ^ 2, by positivity, fun r h0 h1 => ?_⟩
  have hsum := gapCdf_add_neg rough rough_noAtoms (2 * r ^ 5)
  have hz := gapCdf_zero rough rough_noAtoms
  have key : 1 / 2 + m ^ 2 * r ^ 2 ≤ gapCdf rough (2 * r ^ 5) := by
    set g := gaussianReal 0 1 with hg
    have hpush : ∀ t, gapCdf rough t = (g.prod g).real {z | z.2 ^ 5 ≤ t + z.1 ^ 5} := by
      intro t
      unfold gapCdf rough
      rw [← hg, Measure.map_prod_map g g (by fun_prop) (by fun_prop), measureReal_def,
        Measure.map_apply (by fun_prop) (measurableSet_gap t), measureReal_def]
      rfl
    have hA : MeasurableSet {z : ℝ × ℝ | z.2 ^ 5 ≤ 0 + z.1 ^ 5} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have hB : MeasurableSet (Set.Ioc (-r) 0 ×ˢ Set.Ioc 0 r : Set (ℝ × ℝ)) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hdisj : Disjoint {z : ℝ × ℝ | z.2 ^ 5 ≤ 0 + z.1 ^ 5} (Set.Ioc (-r) 0 ×ˢ Set.Ioc 0 r) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h ⟨hx, hy⟩
      have h2 : y ^ 5 ≤ x ^ 5 := by simpa using h
      have h3 := strictMono_fifth.le_iff_le.1 h2
      exact absurd (hy.1.trans_le h3) (not_lt.2 hx.2)
    have hsub : {z : ℝ × ℝ | z.2 ^ 5 ≤ 0 + z.1 ^ 5} ∪ (Set.Ioc (-r) 0 ×ˢ Set.Ioc 0 r)
        ⊆ {z | z.2 ^ 5 ≤ 2 * r ^ 5 + z.1 ^ 5} := by
      rintro ⟨x, y⟩ (h | ⟨hx, hy⟩)
      · have h2 : y ^ 5 ≤ x ^ 5 := by simpa using h
        show y ^ 5 ≤ 2 * r ^ 5 + x ^ 5
        have : 0 ≤ r ^ 5 := by positivity
        linarith
      · show y ^ 5 ≤ 2 * r ^ 5 + x ^ 5
        have h2 : y ^ 5 ≤ r ^ 5 := strictMono_fifth.monotone hy.2
        have h3 : (-r) ^ 5 ≤ x ^ 5 := strictMono_fifth.monotone hx.1.le
        have h4 : (-r) ^ 5 = -r ^ 5 := by ring
        linarith
    have h5 := measureReal_mono (μ := g.prod g) hsub
    rw [measureReal_union hdisj hB, ← hpush, ← hpush, hz, measureReal_prod_prod] at h5
    have i1 := hI (-r) 0 (by linarith) (by linarith) zero_le_one
    have i2 := hI 0 r (by norm_num) h0 h1
    have i3 : m ^ 2 * r ^ 2 ≤ g.real (Set.Ioc (-r) 0) * g.real (Set.Ioc 0 r) := by
      have := mul_le_mul i1 i2 (by nlinarith) measureReal_nonneg
      calc m ^ 2 * r ^ 2 = m * (0 - -r) * (m * (r - 0)) := by ring
        _ ≤ _ := this
    linarith
  exact ⟨key, by linarith⟩

/-! ### CRRA utility to second order in `γ` -/

/-- The first-order effect of risk aversion on `u (c + A) - u c`, up to sign. -/
noncomputable def ent (c : ℝ) : ℝ := c * Real.log c - c

lemma hasDerivAt_ent {c : ℝ} (hc : 0 < c) : HasDerivAt ent (Real.log c) c := by
  unfold ent
  have h := ((hasDerivAt_id' c).mul (Real.hasDerivAt_log hc.ne')).sub (hasDerivAt_id' c)
  refine h.congr_deriv ?_
  field_simp; ring

/-- On `[1/2, 2]` the difference between CRRA utility and `c - γ ent c` rises, with slope at most
`γ ^ 2`. -/
lemma crra_second {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2) : 0 ≤ (crra γ b - b + γ * ent b) - (crra γ a - a + γ * ent a) ∧
      (crra γ b - b + γ * ent b) - (crra γ a - a + γ * ent a) ≤ γ ^ 2 * (b - a) := by
  have hd : ∀ c ∈ Set.Icc a b, HasDerivAt (fun c => crra γ c - c + γ * ent c)
      (c ^ (-γ) - 1 + γ * Real.log c) c := fun c hc => by
    have hc0 : 0 < c := by linarith [hc.1]
    exact ((hasDerivAt_crra hc0).sub (hasDerivAt_id' c)).add ((hasDerivAt_ent hc0).const_mul γ)
  have hbd : ∀ c ∈ Set.Icc a b, 0 ≤ c ^ (-γ) - 1 + γ * Real.log c ∧
      c ^ (-γ) - 1 + γ * Real.log c ≤ γ ^ 2 := by
    intro c hc
    have hc0 : 0 < c := by linarith [hc.1]
    have hl2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have l1 : Real.log c ≤ 1 := (Real.log_le_log hc0 (hc.2.trans hb)).trans hl2
    have l2 : -1 ≤ Real.log c := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (ha.trans hc.1)
      rw [one_div, Real.log_inv] at this; linarith
    rw [Real.rpow_def_of_pos hc0]
    have hz : |Real.log c * -γ| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg g0]
      nlinarith [abs_nonneg (Real.log c), abs_le.2 ⟨l2, l1⟩]
    have e1 := Real.add_one_le_exp (Real.log c * -γ)
    have e2 := Real.abs_exp_sub_one_sub_id_le hz
    have e3 := (abs_le.1 e2).2
    have e4 : (Real.log c * -γ) ^ 2 ≤ γ ^ 2 := by
      have : Real.log c ^ 2 ≤ 1 := by nlinarith
      calc (Real.log c * -γ) ^ 2 = γ ^ 2 * Real.log c ^ 2 := by ring
        _ ≤ γ ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg γ)
        _ = γ ^ 2 := mul_one _
    constructor <;> linarith
  have hcont : ContinuousOn (fun c => crra γ c - c + γ * ent c) (Set.Icc a b) := fun c hc =>
    (hd c hc).continuousAt.continuousWithinAt
  constructor
  · have hm : MonotoneOn (fun c => crra γ c - c + γ * ent c) (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont (fun c hc => ?_) fun c hc => ?_
      · rw [interior_Icc] at hc
        exact (hd c ⟨hc.1.le, hc.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hc
        rw [(hd c ⟨hc.1.le, hc.2.le⟩).deriv]; exact (hbd c ⟨hc.1.le, hc.2.le⟩).1
    have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only at this; linarith
  · have hd2 : ∀ c ∈ Set.Icc a b, HasDerivAt (fun c => γ ^ 2 * c - (crra γ c - c + γ * ent c))
        (γ ^ 2 * 1 - (c ^ (-γ) - 1 + γ * Real.log c)) c := fun c hc =>
      ((hasDerivAt_id' c).const_mul (γ ^ 2)).sub (hd c hc)
    have hm : MonotoneOn (fun c => γ ^ 2 * c - (crra γ c - c + γ * ent c)) (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun c hc => (hd2 c hc).continuousAt.continuousWithinAt) (fun c hc => ?_) fun c hc => ?_
      · rw [interior_Icc] at hc
        exact (hd2 c ⟨hc.1.le, hc.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hc
        rw [(hd2 c ⟨hc.1.le, hc.2.le⟩).deriv]; linarith [(hbd c ⟨hc.1.le, hc.2.le⟩).2]
    have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only at this; linarith

/-! ### The economy -/

local notation "𝐞" => Real.exp 1

lemma e_lower : (8 : ℝ) / 3 ≤ 𝐞 := by
  have := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  norm_num [sum_range_succ, Nat.factorial] at this
  linarith

/-- Loss of the government from the first-order effect of risk aversion, at consumption `c`. -/
lemma ent_gap {c : ℝ} (h1 : 3 * 𝐞 / 16 ≤ c) (h2 : c ≤ 5 * 𝐞 / 16) :
    (c ≤ 𝐞 / 4 → ent (c + 𝐞 / 4) - ent c ≤ -(4 / 9) * (𝐞 / 4 - c)) ∧
      (𝐞 / 4 ≤ c → 4 / 9 * (c - 𝐞 / 4) ≤ ent (c + 𝐞 / 4) - ent c) := by
  have he : 0 < 𝐞 := Real.exp_pos 1
  -- at `e / 4` the two effects cancel
  have h0 : ent (𝐞 / 4 + 𝐞 / 4) - ent (𝐞 / 4) = 0 := by
    have l4 : Real.log (𝐞 / 4) = 1 - 2 * Real.log 2 := by
      rw [Real.log_div he.ne' (by norm_num), Real.log_exp,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have l2 : Real.log (𝐞 / 4 + 𝐞 / 4) = 1 - Real.log 2 := by
      rw [show 𝐞 / 4 + 𝐞 / 4 = 𝐞 / 2 by ring, Real.log_div he.ne' two_ne_zero, Real.log_exp]
    unfold ent
    rw [l4, l2]; ring
  have hd : ∀ x ∈ Set.Icc (3 * 𝐞 / 16) (5 * 𝐞 / 16),
      HasDerivAt (fun x => ent (x + 𝐞 / 4) - ent x - 4 / 9 * x)
        (Real.log (x + 𝐞 / 4) - Real.log x - 4 / 9) x := fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have := (((hasDerivAt_ent (by linarith : 0 < x + 𝐞 / 4)).comp_add_const x (𝐞 / 4)).sub
      (hasDerivAt_ent hx0)).sub ((hasDerivAt_id' x).const_mul (4 / 9))
    rwa [mul_one] at this
  have hm : MonotoneOn (fun x => ent (x + 𝐞 / 4) - ent x - 4 / 9 * x)
      (Set.Icc (3 * 𝐞 / 16) (5 * 𝐞 / 16)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (hd c hc).continuousAt.continuousWithinAt) (fun c hc => ?_) fun c hc => ?_
    · rw [interior_Icc] at hc
      exact (hd c ⟨hc.1.le, hc.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hc
      rw [(hd c ⟨hc.1.le, hc.2.le⟩).deriv]
      have hc0 : 0 < c := by linarith [hc.1]
      have hc1 : 0 < c + 𝐞 / 4 := by linarith
      -- `log (x / y) ≤ x / y - 1` with `x = c`, `y = c + e / 4`
      have h3 := Real.log_le_sub_one_of_pos (div_pos hc0 hc1)
      rw [Real.log_div hc0.ne' hc1.ne'] at h3
      have h4 : c / (c + 𝐞 / 4) ≤ 5 / 9 := by
        rw [div_le_div_iff₀ hc1 (by norm_num)]; linarith [hc.2]
      linarith
  have m4 : 𝐞 / 4 ∈ Set.Icc (3 * 𝐞 / 16) (5 * 𝐞 / 16) := ⟨by linarith, by linarith⟩
  constructor
  · intro h
    have := hm ⟨h1, h2⟩ m4 h
    simp only at this; linarith
  · intro h
    have := hm m4 ⟨h1, h2⟩ h
    simp only at this; linarith

/-- Difference of the values of the two debt levels when the high level has probability `s`. -/
noncomputable def roughGap (γ s : ℝ) : ℝ :=
  crra γ (5 * 𝐞 / 16 - 𝐞 / 8 * s + 𝐞 / 4) - crra γ (5 * 𝐞 / 16 - 𝐞 / 8 * s) - 𝐞 / 4

lemma roughGap_bounds {γ s : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 ≤ s → γ * (s - 1 / 2) / 9 ≤ roughGap γ s) ∧
      (s ≤ 1 / 2 → roughGap γ s ≤ γ ^ 2 - γ * (1 / 2 - s) / 9) := by
  have e1 := e_lower
  have e2 := Real.exp_one_lt_three
  set c := 5 * 𝐞 / 16 - 𝐞 / 8 * s with hc
  have c1 : 3 * 𝐞 / 16 ≤ c := by rw [hc]; nlinarith [hs.2]
  have c2 : c ≤ 5 * 𝐞 / 16 := by rw [hc]; nlinarith [hs.1]
  obtain ⟨a1, a2⟩ := crra_second g0 g1 (a := c) (b := c + 𝐞 / 4) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨b1, b2⟩ := ent_gap c1 c2
  have hD : roughGap γ s = (crra γ (c + 𝐞 / 4) - (c + 𝐞 / 4) + γ * ent (c + 𝐞 / 4)
      - (crra γ c - c + γ * ent c)) - γ * (ent (c + 𝐞 / 4) - ent c) := by
    unfold roughGap; ring
  rw [hD]
  constructor
  · intro h
    have h3 : 𝐞 / 4 - c = 𝐞 / 8 * (s - 1 / 2) := by rw [hc]; ring
    have h4 := b1 (by rw [← sub_nonneg, h3]; exact mul_nonneg (by positivity) (by linarith))
    rw [h3] at h4
    have h5 : 1 / 9 * (s - 1 / 2) ≤ -(ent (c + 𝐞 / 4) - ent c) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 g0
    linarith
  · intro h
    have h3 : c - 𝐞 / 4 = 𝐞 / 8 * (1 / 2 - s) := by rw [hc]; ring
    have h4 := b2 (by rw [← sub_nonneg, h3]; exact mul_nonneg (by positivity) (by linarith))
    rw [h3] at h4
    have h5 : 1 / 9 * (1 / 2 - s) ≤ ent (c + 𝐞 / 4) - ent c := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 g0
    have h7 : γ ^ 2 * (c + 𝐞 / 4 - c) ≤ γ ^ 2 := by nlinarith [sq_nonneg γ]
    linarith

lemma gapCdf_eq_choiceLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    gapCdf ν t = choiceLaw (Measure.pi fun _ : Fin 2 => ν) ![0, t] 1 := by
  rw [choiceLaw_one]; simp

lemma continuous_gapCdf {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ a, ν {a} = 0) :
    Continuous (gapCdf ν) := by
  have h : gapCdf ν = fun t => choiceLaw (Measure.pi fun _ : Fin 2 => ν) ![0, t] 1 :=
    funext (gapCdf_eq_choiceLaw ν)
  rw [h]
  refine (continuous_choiceLaw (noTies_pi _ hν) 1).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_id

/-- Three self-reproducing probabilities of the high debt level. -/
lemma rough_roots : ∃ ε > 0, ∀ γ, 0 < γ → γ < ε → ∃ x : Fin 3 → ℝ,
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1 ∧ gapCdf rough (roughGap γ (x i)) = x i) ∧ StrictMono x := by
  obtain ⟨k, hk, H⟩ := rough_gap
  set B := min 1 (k ^ 2 / 6498) with hB
  have hB0 : 0 < B := lt_min one_pos (by positivity)
  refine ⟨min (1 / 40) (k * B ^ 2 / 19), lt_min (by norm_num) (by positivity), fun γ g0 g1 => ?_⟩
  have g2 : γ < 1 / 40 := g1.trans_le (min_le_left _ _)
  have g3 : γ < k * B ^ 2 / 19 := g1.trans_le (min_le_right _ _)
  -- the size of the shocks to look at
  set r := √(19 * γ / k) with hr
  have hr2 : r ^ 2 = 19 * γ / k := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrB : r ≤ B := by
    refine Real.sqrt_le_iff.2 ⟨hB0.le, ?_⟩
    rw [div_le_iff₀ hk]
    rw [lt_div_iff₀ (by norm_num)] at g3
    linarith
  have hr1 : r ≤ 1 := hrB.trans (min_le_left _ _)
  have hrk : r ≤ k ^ 2 / 6498 := hrB.trans (min_le_right _ _)
  have hkr : k * r ^ 2 = 19 * γ := by rw [hr2]; field_simp
  have h5 : 2 * r ^ 5 ≤ γ ^ 2 / 9 := by
    have e1 : 2 * r ^ 5 = 2 * r * (19 * γ / k) ^ 2 := by rw [← hr2]; ring
    have e2 : 2 * (k ^ 2 / 6498) * (19 * γ / k) ^ 2 = γ ^ 2 / 9 := by field_simp; norm_num
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  obtain ⟨u1, u2⟩ := H r hr0 hr1
  have hmono := (gapCdf_strictMono rough).monotone
  have hsum := gapCdf_add_neg rough rough_noAtoms
  have hcont : ContinuousOn (fun s => gapCdf rough (roughGap γ s)) (Set.Icc 0 1) := by
    refine (continuous_gapCdf rough_noAtoms).comp_continuousOn ?_
    have hu : ∀ A : ℝ, 0 ≤ A → ContinuousOn (fun s => crra γ (5 * 𝐞 / 16 - 𝐞 / 8 * s + A))
        (Set.Icc 0 1) := fun A hA s hs => by
      have he : 0 < 𝐞 := Real.exp_pos 1
      have hp : 0 < 5 * 𝐞 / 16 - 𝐞 / 8 * s + A := by nlinarith [hs.2]
      exact ((hasDerivAt_crra hp).continuousAt.comp
        (f := fun s => 5 * 𝐞 / 16 - 𝐞 / 8 * s + A) (by fun_prop)).continuousWithinAt
    have h0 := hu 0 le_rfl
    simp only [add_zero] at h0
    exact ((hu (𝐞 / 4) (by positivity)).sub h0).sub continuousOn_const
  refine three_roots hcont (fun ρ _ => ⟨gapCdf_pos rough _, ?_⟩) (a := 1 / 2 - 18 * γ)
    (b := 1 / 2 + γ) (by linarith) (by linarith) (by linarith) ?_ ?_
  · have := gapCdf_pos rough (-roughGap γ ρ); have := hsum (roughGap γ ρ); linarith
  · have h6 := (roughGap_bounds g0.le (by linarith) (s := 1 / 2 - 18 * γ)
      ⟨by linarith, by linarith⟩).2 (by linarith)
    have h7 : roughGap γ (1 / 2 - 18 * γ) ≤ -(2 * r ^ 5) := by nlinarith
    exact (hmono h7).trans_lt (by linarith)
  · have h6 := (roughGap_bounds g0.le (by linarith) (s := 1 / 2 + γ)
      ⟨by linarith, by linarith⟩).1 (by linarith)
    have h7 : 2 * r ^ 5 ≤ roughGap γ (1 / 2 + γ) := by
      refine h5.trans (le_trans (le_of_eq ?_) h6); ring
    exact lt_of_lt_of_le (by linarith) (hmono h7)

/-- Two debt levels, no private information, bond values `1` and `1 / 2`. -/
noncomputable def roughEco (β δ : ℝ) (hδ : 0 < δ) : Economy (Fin 2) Unit Unit where
  debt := ![𝐞 / (4 * δ), 𝐞 / (4 * δ) + 𝐞 / (2 * δ)]
  debt_mono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have : 0 < 𝐞 / (2 * δ) := by positivity
    linarith
  b0 := 0
  lam := 1
  y := 𝐞 / 16
  g := fun _ => 0
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_sum := by simp
  β := β
  δ := δ
  δ_pos := hδ
  prS := fun _ => 1
  prS_nonneg := fun _ => zero_le_one
  prS_sum := by simp
  V := fun _ => ![0, -(𝐞 / (4 * β))]
  Q := fun _ => ![1, 1 / 2]

section

variable {β δ : ℝ} (hδ : 0 < δ)

lemma rough_issue (j : Fin 2) : (roughEco β δ hδ).resid ≤ (roughEco β δ hδ).debt j := by
  have h0 : (roughEco β δ hδ).resid = 0 := by show (1 - (1 : ℝ)) * 0 = 0; ring
  rw [h0]
  have h1 : 0 < 𝐞 / (4 * δ) := by positivity
  have h2 : 0 < 𝐞 / (2 * δ) := by positivity
  fin_cases j <;> simp [roughEco] <;> linarith

lemma rough_accept (k : Fin 2) : (roughEco β δ hδ).accept k = univ.filter (k ≤ ·) :=
  accept_issue _ (rough_issue hδ k)

lemma rough_inc : (roughEco β δ hδ).inc 0 = 𝐞 / (4 * δ) ∧ (roughEco β δ hδ).inc 1 = 𝐞 / (2 * δ) := by
  have q := fun j => (roughEco β δ hδ).market_clears j
  have q0 := q 0; have q1 := q 1
  unfold Economy.quantity at q0 q1
  rw [sum_filter, Fin.sum_univ_two] at q0 q1
  simp [rough_accept] at q0 q1
  simp [roughEco] at q0 q1 ⊢
  exact ⟨q0, by linarith⟩

lemma rough_revenue (p : Fin 2 → ℝ) : (roughEco β δ hδ).revenue p 0 = p 0 * (𝐞 / (4 * δ)) ∧
    (roughEco β δ hδ).revenue p 1 = p 0 * (𝐞 / (4 * δ)) + p 1 * (𝐞 / (2 * δ)) := by
  obtain ⟨i0, i1⟩ := rough_inc (β := β) hδ
  unfold Economy.revenue
  rw [sum_filter, sum_filter, Fin.sum_univ_two, Fin.sum_univ_two, i0, i1]
  simp [rough_accept]

lemma rough_EQ (j : Fin 2) : (roughEco β δ hδ).EQ j = ![1, 1 / 2] j := by
  simp [Economy.EQ, roughEco]

lemma rough_equilibrium (hβ : 0 < β) {γ s : ℝ} (hs : gapCdf rough (roughGap γ s) = s) :
    ∃ π, IsEquilibrium (roughEco β δ hδ) (choiceLaw (Measure.pi fun _ : Fin 2 => rough)) (crra γ)
      ![δ * (1 - s / 2), δ / 2] π := by
  set E := roughEco β δ hδ with hE
  set p : Fin 2 → ℝ := ![δ * (1 - s / 2), δ / 2] with hp
  set P := choiceLaw (Measure.pi fun _ : Fin 2 => rough) with hP
  obtain ⟨r0, r1⟩ := rough_revenue (β := β) hδ p
  have hcons : ∀ j, E.cons p () j = 𝐞 / 16 + E.revenue p j := fun j => by
    show 𝐞 / 16 - 0 - 0 + E.revenue p j = _; ring
  have c0 : E.cons p () 0 = 5 * 𝐞 / 16 - 𝐞 / 8 * s := by
    rw [hcons, r0, hp]; simp only [Matrix.cons_val_zero]; field_simp; ring
  have c1 : E.cons p () 1 = 5 * 𝐞 / 16 - 𝐞 / 8 * s + 𝐞 / 4 := by
    rw [hcons, r1, hp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have v0 : E.β * E.EV 0 = 0 := by simp [hE, Economy.EV, roughEco]
  have v1 : E.β * E.EV 1 = -(𝐞 / 4) := by
    simp [hE, Economy.EV, roughEco]; field_simp
  have hgap : E.val (crra γ) p () 1 - E.val (crra γ) p () 0 = roughGap γ s := by
    unfold Economy.val; rw [c0, c1, v0, v1]; unfold roughGap; ring
  have p1 : P (E.val (crra γ) p ()) 1 = s := by rw [hP, choiceLaw_one, hgap, hs]
  have p0 : P (E.val (crra γ) p ()) 0 = 1 - s := by
    have := sum_choiceLaw (noTies_pi (ι := Fin 2) rough rough_noAtoms) (E.val (crra γ) p ())
    rw [Fin.sum_univ_two] at this
    rw [← hP] at this; linarith
  refine ⟨fun _ j => P (E.val (crra γ) p ()) j, fun _ _ => rfl, fun k => ?_⟩
  have hμ : ∀ F : Unit → ℝ, ∑ x, E.μ x * F x = F () := fun F => by simp [hE, roughEco]
  rw [hμ, hμ]
  show _ = δ * _
  rw [rough_accept, sum_filter, sum_filter, Fin.sum_univ_two, Fin.sum_univ_two, p0, p1, rough_EQ,
    rough_EQ, hp]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, ite_true,
      Fin.zero_le]
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, ite_true,
      Fin.le_zero_iff, one_ne_zero, ite_false]
    ring

end

/-- **Two debt levels, independent shocks, no uniqueness.** The shocks are independent draws from
the law of the fifth power of a standard normal variable, which has no atoms and full support. One
economy with two debt levels, bond values between zero and one and positive consumption has three
equilibria with different bids for the first increment for every CRRA coefficient `γ ∈ (0, ε)`. -/
theorem pair_counterexample {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ E : Economy (Fin 2) Unit Unit, E.β = β ∧ E.δ = δ ∧ (∀ s j, 0 ≤ E.Q s j ∧ E.Q s j ≤ 1) ∧
      (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) ∧
      ∃ ε > 0, ∀ γ, 0 < γ → γ < ε →
        ThreeGrid E (choiceLaw (Measure.pi fun _ : Fin 2 => rough)) (crra γ) := by
  refine ⟨roughEco β δ hδ, rfl, rfl, fun s j => ?_, fun p hp x j => ?_, ?_⟩
  · fin_cases j <;> simp [roughEco]; norm_num
  · have hnn : ∀ k, 0 ≤ p k := fun k => by
      obtain ⟨⟨i, hi⟩, -⟩ := hp k
      refine le_trans ?_ hi
      rw [rough_EQ]
      refine mul_nonneg hδ.le ?_
      fin_cases i <;> simp
    have hr : 0 ≤ (roughEco β δ hδ).revenue p j := sum_nonneg fun k _ =>
      mul_nonneg (hnn k) ((roughEco β δ hδ).inc_nonneg (rough_issue hδ k))
    show 0 < 𝐞 / 16 - 0 - 0 + _
    have : 0 < 𝐞 := Real.exp_pos 1
    linarith
  · obtain ⟨ε, hε, h⟩ := rough_roots
    refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
    obtain ⟨x, hx, hm⟩ := h γ g0 g1
    choose π hπ using fun i => rough_equilibrium (β := β) hδ hβ (hx i).2
    refine ⟨_, π, hπ, 0, ?_, fun i i' hii => ?_⟩
    · rw [(rough_inc hδ).1]; positivity
    · simp only [Matrix.cons_val_zero] at hii
      have h1 := mul_left_cancel₀ hδ.ne' hii
      exact hm.injective (by linarith)

end OR02
