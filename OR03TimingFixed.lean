import OR03TimingProb

/-! The two Bellman equations. The only change is the location of the outside option
with respect to integration over the two taste shocks. The value is recomputed at each price. -/

open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

def surplus (M : Measure Shock) (seen : Bool) (d a c : ℝ) :=
  if seen then ∫ ε, max d (rep a c ε) ∂M else max d (emax M a c)

def outside (b : ℝ) (u : ℝ → ℝ) (s : I) :=
  u (b+1) - cost b s + β * ((u (b+1) - (cost b 0 + cost b 1) / 2) / (1 - β))

lemma outside_eq (b : ℝ) (u : ℝ → ℝ) (s : I) :
    outside b u s = u (b+1) - cost b s + β * ((outside b u 0 + outside b u 1) / 2) := by
  unfold outside β
  ring

def step (M : Measure Shock) (seen : Bool) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) (V : Val) : Val :=
  fun s i => surplus M seen (outside b u s) (v0 b u V i) (v1 b u t V i)

variable {M : Measure Shock} [IsProbabilityMeasure M]

lemma int_post (hM : FiniteMom M) (d a c : ℝ) :
    Integrable (fun ε => max d (rep a c ε)) M :=
  (integrable_const d).sup (emax_integrable hM a c)

lemma surplus_close (hM : FiniteMom M) {a c a' c' e : ℝ} (seen : Bool) (d : ℝ)
    (ha : |a - a'| ≤ e) (hc : |c - c'| ≤ e) :
    |surplus M seen d a c - surplus M seen d a' c'| ≤ e := by
  have hd : |d-d| ≤ e := by simpa using (abs_nonneg _).trans ha
  unfold surplus
  split_ifs
  · rw [← integral_sub (int_post hM _ _ _) (int_post hM _ _ _)]
    refine abs_integral_le_integral_abs.trans ?_
    have h := ((int_post hM d a c).sub (int_post hM d a' c')).abs
    have hh : (∫ _ : Shock, e ∂M) = e := by simp
    refine le_trans (integral_mono h (integrable_const e) ?_) hh.le
    intro ε
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    refine max_le hd ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    simp only [add_sub_add_right_eq_sub]
    exact max_le ha hc
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hd (emax_close hM ha hc))

lemma value_dist (V W : Val) (s i : I) : |V s i - W s i| ≤ dist V W := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (V s) (W s) i).trans (dist_le_pi_dist V W s)

lemma avg_close (V W : Val) (i : I) (a : ℝ) :
    |a + β * ((V 0 i + V 1 i) / 2) - (a + β * ((W 0 i + W 1 i) / 2))| ≤
      β * dist V W := by
  have h0 := abs_le.mp (value_dist V W 0 i)
  have h1 := abs_le.mp (value_dist V W 1 i)
  unfold β
  rw [abs_le]; constructor <;> linarith

def rate : NNReal := ⟨β, by norm_num [β]⟩

lemma step_contract (hM : FiniteMom M) (seen : Bool) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    ContractingWith rate (step M seen b u t) := by
  have hβ : 0 ≤ β := by norm_num [β]
  have h1 : β < 1 := by norm_num [β]
  refine ⟨by exact_mod_cast (show (rate : ℝ) < 1 from h1), LipschitzWith.of_dist_le_mul ?_⟩
  intro V W
  have nn := mul_nonneg hβ (dist_nonneg (x := V) (y := W))
  refine (dist_pi_le_iff nn).2 fun s => (dist_pi_le_iff nn).2 fun i => ?_
  rw [Real.dist_eq]
  exact surplus_close hM seen _ (avg_close V W 0 _) (avg_close V W 1 _)

def valAt (hM : FiniteMom M) (seen : Bool) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : Val :=
  (step_contract hM seen b u t).fixedPoint _

lemma valAt_eq (hM : FiniteMom M) (seen : Bool) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) (s i : I) :
    valAt hM seen b u t s i = step M seen b u t (valAt hM seen b u t) s i :=
  (congrFun (congrFun (step_contract hM seen b u t).fixedPoint_isFixedPt s) i).symm

def band := Set.Icc (3/10 : ℝ) (4/5)

lemma amount {b t : ℝ} (hb : 0 < b) (ht : t ∈ band) (i : I) :
    b + 1 - ![0,b] i ∈ Set.Icc 1 (1 + 2 * b) ∧
    b + 1 - ![0,b] i + t*b ∈ Set.Icc 1 (1 + 2 * b) := by
  have hm := mul_le_mul_of_nonneg_right ht.1 hb.le
  have hp := mul_le_mul_of_nonneg_right ht.2 hb.le
  fin_cases i <;> simp <;> constructor <;> constructor <;> linarith

lemma benefit_dist {b γ t t' : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ)
    (ht : t ∈ band) (ht' : t' ∈ band) (V : Val) (i : I) :
    |v1 b (crra γ) t V i - v1 b (crra γ) t' V i| ≤ b * dist t t' := by
  unfold v1
  rw [add_sub_add_right_eq_sub]
  refine (crra_slope one_pos hγ (amount hb ht i).2.1 (amount hb ht' i).2.1).trans ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hb, Real.one_rpow,
    Real.dist_eq, one_mul]
  exact le_of_eq (mul_comm _ _)

lemma valAt_cont (hM : FiniteMom M) (seen : Bool) {b γ : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ) :
    ContinuousOn (valAt hM seen b (crra γ)) band := by
  have h1 : 0 < 1 - β := by norm_num [β]
  refine LipschitzOnWith.continuousOn (K := ⟨b/(1-β), by positivity⟩)
    (LipschitzOnWith.of_dist_le_mul ?_)
  intro t ht t' ht'
  change _ ≤ b / (1 - β) * dist t t'
  rw [div_mul_eq_mul_div]
  refine (step_contract hM seen b (crra γ) t).dist_fixedPoint_fixedPoint_of_dist_le'
    (step M seen b (crra γ) t') (step_contract hM seen b (crra γ) t).fixedPoint_isFixedPt
    (step_contract hM seen b (crra γ) t').fixedPoint_isFixedPt ?_
  intro V
  have nn := mul_nonneg hb.le (dist_nonneg (x := t) (y := t'))
  refine (dist_pi_le_iff nn).2 fun s => (dist_pi_le_iff nn).2 fun i => ?_
  rw [Real.dist_eq]
  unfold step
  exact surplus_close hM seen _ (by simp [nn]) (benefit_dist hb hγ ht ht' V i)

end OR03.Timing
