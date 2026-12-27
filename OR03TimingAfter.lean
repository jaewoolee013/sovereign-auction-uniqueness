import OR03TimingBounds

/-! The lender's price map, with endogenous continuation values and the observed default option. -/

open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

variable {M : Measure Shock} [IsProbabilityMeasure M] {b γ κ : ℝ} {u : ℝ → ℝ}

/-- The repayment probability as a function of the trial price. -/
def repay (hM : FiniteMom M) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : Val :=
  fun s i => prob M (outside b u s) (v0 b u (valAt hM true b u t) i)
    (v1 b u t (valAt hM true b u t) i)

def residual (hM : FiniteMom M) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  δ * ((repay hM b u t 0 1 + repay hM b u t 1 1) / 2) - t

lemma post_of_root (hM : FiniteMom M) {t : ℝ} (h : residual hM b u t = 0) :
    Post M b u t (outside b u) (valAt hM true b u t) (repay hM b u t) :=
  ⟨outside_eq b u, valAt_eq hM true b u t, fun _ _ => rfl, (sub_eq_zero.mp h).symm⟩

lemma repay_cont (hκ : 0 < κ) (hM : FiniteMom (law κ)) (hb : 0 < b) (hγ : 0 ≤ γ)
    (s i : I) : ContinuousOn (fun t => repay hM b (crra γ) t s i) band := by
  have hv := valAt_cont hM true hb hγ
  have hc : ContinuousOn (fun t : ℝ => crra γ (b + 1 - ![0,b] i + t*b)) band := by
    refine LipschitzOnWith.continuousOn (K := ⟨b,hb.le⟩)
      (LipschitzOnWith.of_dist_le_mul ?_)
    intro t ht t' ht'
    rw [Real.dist_eq]
    have h := benefit_dist hb hγ ht ht' 0 i
    unfold v1 at h
    rw [add_sub_add_right_eq_sub] at h
    exact h
  unfold repay
  apply prob_cont hκ
  · unfold v0; fun_prop
  · unfold v1; fun_prop

lemma residual_cont (hκ : 0 < κ) (hM : FiniteMom (law κ)) (hb : 0 < b) (hγ : 0 ≤ γ) :
    ContinuousOn (residual hM b (crra γ)) band := by
  have h0 := repay_cont hκ hM hb hγ 0 1
  have h1 := repay_cont hκ hM hb hγ 1 1
  unfold residual
  fun_prop

lemma safe (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) {t : ℝ} (ht : t ∈ band) :
    49 / 50 ≤ repay hM b u t 0 1 := by
  apply high_prob hb hM hK
  have h := (abs_le.mp (score_bounds hM hb hK hu true ht 1).2).1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  linarith [(outside_bounds hb hu).1.2, mul_le_mul_of_nonneg_right ht.1 hb.le]

lemma risky_low (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) {t : ℝ} (ht : t ∈ band) (ht' : t ≤ 1 / 2) :
    repay hM b u t 1 1 ≤ 1 / 50 := by
  apply low_prob hb hM hK
  · have h := (abs_le.mp (score_bounds hM hb hK hu true ht 1).1).2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith [(outside_bounds hb hu).2.1]
  · have h := (abs_le.mp (score_bounds hM hb hK hu true ht 1).2).2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith [(outside_bounds hb hu).2.1, mul_le_mul_of_nonneg_right ht' hb.le]

lemma risky_high (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) {t : ℝ} (ht : t ∈ band) (ht' : 7 / 10 ≤ t) :
    49 / 50 ≤ repay hM b u t 1 1 := by
  apply high_prob hb hM hK
  have h := (abs_le.mp (score_bounds hM hb hK hu true ht 1).2).1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  linarith [(outside_bounds hb hu).2.2, mul_le_mul_of_nonneg_right ht' hb.le]

lemma signs (hκ : 0 < κ) (hM : FiniteMom (law κ)) (hb : 0 < b)
    (hK : K (law κ) ≤ b / 1000) (hu : LinearBand b u) :
    0 < residual hM b u (3/10) ∧ residual hM b u (1/2) < 0 ∧
    0 < residual hM b u (7/10) ∧ residual hM b u (4/5) < 0 := by
  have h (t : ℝ) (s : I) : 0 < repay hM b u t s 1 ∧ repay hM b u t s 1 < 1 :=
    gumbel_prob hκ _ _ _
  unfold residual δ
  refine ⟨?_,?_,?_,?_⟩
  · linarith [safe hM hb hK hu (t := 3/10) (by norm_num [band]), (h (3/10) 1).1]
  · linarith [risky_low hM hb hK hu (t := 1/2) (by norm_num [band]) le_rfl, (h (1/2) 0).2]
  · linarith [safe hM hb hK hu (t := 7/10) (by norm_num [band]),
      risky_high hM hb hK hu (t := 7/10) (by norm_num [band]) le_rfl]
  · linarith [(h (4/5) 0).2, (h (4/5) 1).2]

lemma three_bands (hκ : 0 < κ) (hM : FiniteMom (law κ)) (hb : 0 < b)
    (hK : K (law κ) ≤ b / 1000) (hγ : 0 ≤ γ) (hu : LinearBand b (crra γ)) :
    InBand (law κ) b (crra γ) (3/10) (1/2) ∧ InBand (law κ) b (crra γ) (1/2) (7/10) ∧
    InBand (law κ) b (crra γ) (7/10) (4/5) := by
  have hc := residual_cont hκ hM hb hγ
  obtain ⟨a,c,d,e⟩ := signs hκ hM hb hK hu
  have root {l r : ℝ} (hr : 0 ∈ residual hM b (crra γ) '' Set.Ioo l r) :
      InBand (law κ) b (crra γ) l r := by
    obtain ⟨t,ht,he⟩ := hr
    exact ⟨t,ht,_,_,_,post_of_root hM he⟩
  refine ⟨root (intermediate_value_Ioo' (by norm_num)
    (hc.mono (Set.Icc_subset_Icc le_rfl (by norm_num))) ⟨c,a⟩),
    root (intermediate_value_Ioo (by norm_num)
    (hc.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))) ⟨c,d⟩),
    root (intermediate_value_Ioo' (by norm_num)
    (hc.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) ⟨e,d⟩)⟩

end OR03.Timing
