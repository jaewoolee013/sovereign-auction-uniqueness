import OR03TimingDefs

/-! Repayment probabilities under observation, from the primitive Gumbel law. -/
open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

lemma gumbel_cdf {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    gumbel κ (Set.Iic x) = ENNReal.ofReal (Real.exp (-Real.exp (-κ*x))) := by
  unfold gumbel
  rw [Measure.map_apply (measurable_gumbelMap κ) measurableSet_Iic,
    ← exp_tail (Real.exp_pos _).le]
  apply measure_congr
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [exp_pos_ae] with z hz
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [div_le_iff₀ hκ, ← Real.log_le_log_iff (Real.exp_pos _) hz, Real.log_exp]
  constructor <;> intro h <;> linarith

lemma prob_eq {κ : ℝ} (hκ : 0 < κ) (d a c : ℝ) :
    prob (law κ) d a c =
      1 - Real.exp (-Real.exp (-κ*(d-a)) + -Real.exp (-κ*(d-c))) := by
  have e : {ε : Shock | d < rep a c ε} = {ε : Shock | rep a c ε ≤ d}ᶜ := by
    ext ε; simp
  have f : {ε : Shock | rep a c ε ≤ d} =
      Set.pi Set.univ (fun j : I => Set.Iic (d - ![a,c] j)) := by
    ext ε
    simp only [Set.mem_ofPred_eq, rep, max_le_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Iic]
    constructor
    · intro h j
      fin_cases j <;> simp <;> linarith [h.1, h.2]
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp at h0 h1
      constructor <;> linarith
  have hm : MeasurableSet {ε : Shock | rep a c ε ≤ d} :=
    measurableSet_le (by unfold rep; fun_prop) measurable_const
  unfold prob
  rw [e, probReal_compl_eq_one_sub hm, measureReal_def, f, law, Measure.pi_pi,
    Fin.prod_univ_two, gumbel_cdf hκ, gumbel_cdf hκ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.exp_add]
  simp

lemma gumbel_prob {κ : ℝ} (hκ : 0 < κ) (d a c : ℝ) :
    0 < prob (law κ) d a c ∧ prob (law κ) d a c < 1 := by
  rw [prob_eq hκ]
  constructor
  · apply sub_pos.mpr
    rw [Real.exp_lt_one_iff]
    linarith [Real.exp_pos (-κ*(d-a)), Real.exp_pos (-κ*(d-c))]
  · exact sub_lt_self _ (Real.exp_pos _)

lemma prob_cont {κ d : ℝ} (hκ : 0 < κ) {a c : ℝ → ℝ} {S : Set ℝ}
    (ha : ContinuousOn a S) (hc : ContinuousOn c S) :
    ContinuousOn (fun t => prob (law κ) d (a t) (c t)) S := by
  simp only [prob_eq hκ]
  fun_prop

def mass (ε : Shock) : ℝ := |ε 0| + |ε 1|

def K (M : Measure Shock) := ∫ ε, mass ε ∂M

def FiniteMom (M : Measure Shock) : Prop := ∀ j, Integrable (fun ε : Shock => ε j) M

variable {M : Measure Shock}

lemma mass_int (hM : FiniteMom M) : Integrable mass M :=
  (hM 0).abs.add (hM 1).abs

lemma mass_nn (ε : Shock) : 0 ≤ mass ε := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma K_nn : 0 ≤ K M := integral_nonneg mass_nn

variable [IsProbabilityMeasure M]

lemma tail {b : ℝ} (hb : 0 < b) (hM : FiniteMom M) (hk : K M ≤ b / 1000) :
    M.real {ε | b / 20 ≤ mass ε} ≤ 1 / 50 := by
  have h : b / 20 * M.real {ε | b / 20 ≤ mass ε} ≤ K M :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall mass_nn) (mass_int hM) _
  apply le_of_mul_le_mul_left _ hb
  linarith

lemma high_prob {b d a c : ℝ} (hb : 0 < b) (hM : FiniteMom M)
    (hk : K M ≤ b / 1000) (hc : d + b / 20 ≤ c) :
    49 / 50 ≤ prob M d a c := by
  have hm : MeasurableSet {ε : Shock | b / 20 ≤ mass ε} :=
    measurableSet_le measurable_const (by unfold mass; fun_prop)
  have h : M.real {ε | b / 20 ≤ mass ε}ᶜ ≤ prob M d a c := by
    refine measureReal_mono ?_
    intro ε hε
    have ht : mass ε < b / 20 := lt_of_not_ge hε
    unfold mass at ht
    exact lt_of_lt_of_le (by linarith [neg_le_abs (ε 1), abs_nonneg (ε 0)])
      (le_max_right (a + ε 0) (c + ε 1))
  rw [probReal_compl_eq_one_sub hm] at h
  linarith [tail hb hM hk]

lemma low_prob {b d a c : ℝ} (hb : 0 < b) (hM : FiniteMom M)
    (hk : K M ≤ b / 1000) (ha : a + b / 20 ≤ d) (hc : c + b / 20 ≤ d) :
    prob M d a c ≤ 1 / 50 := by
  refine le_trans (measureReal_mono ?_) (tail hb hM hk)
  intro ε hε
  change d < max (a + ε 0) (c + ε 1) at hε
  change b / 20 ≤ |ε 0| + |ε 1|
  rcases lt_max_iff.mp hε with h | h
  · linarith [le_abs_self (ε 0), abs_nonneg (ε 1)]
  · linarith [le_abs_self (ε 1), abs_nonneg (ε 0)]

end OR03.Timing
