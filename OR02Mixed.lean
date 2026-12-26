import OR02Character

/-!
# O-R02, private information about continuation values

Type `s` is drawn uniformly and gives debt level `s` an extra continuation payoff `c`. Conditional
on the type the shocks are independent Gumbel, so each type's choice law is logit. The averaged
choice law is exchangeable but not logit, and the multiplicity theorem applies. Private information
about spending does not have this effect (`PrivateAuction.exists_unique`).
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

/-- extra payoff of type `s` -/
noncomputable def favour (c : ℝ) (s j : Fin 3) : ℝ := if j = s then c else 0

/-- Shocks of a government whose privately known type favours one of three debt levels by `c`. -/
noncomputable def typedShock (κ c : ℝ) : Measure (Fin 3 → ℝ) :=
  ∑ s, (3 : ENNReal)⁻¹ • (iid (gumbel κ)).map fun ε j => ε j + favour c s j

lemma measurable_shift (w : Fin 3 → ℝ) : Measurable fun (ε : Fin 3 → ℝ) j => ε j + w j := by
  fun_prop

section

variable {κ c : ℝ}

lemma gumbel_prob (κ : ℝ) : IsProbabilityMeasure (gumbel κ) := by
  unfold gumbel; infer_instance

lemma typedShock_apply (κ c : ℝ) {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    typedShock κ c A
      = ∑ s, (3 : ENNReal)⁻¹ * iid (gumbel κ) {ε | (fun j => ε j + favour c s j) ∈ A} := by
  unfold typedShock
  rw [_root_.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_shift _) hA]; rfl

lemma typedShock_prob (κ c : ℝ) : IsProbabilityMeasure (typedShock κ c) := by
  have := gumbel_prob κ
  have : IsProbabilityMeasure (iid (gumbel κ)) := by unfold iid; infer_instance
  constructor
  rw [typedShock_apply _ _ MeasurableSet.univ]
  simp [ENNReal.mul_inv_cancel]

lemma typedShock_noTies (hκ : 0 < κ) (c : ℝ) : NoTies (typedShock κ c) := by
  intro i j hij a
  have hms : MeasurableSet {ε : Fin 3 → ℝ | ε i - ε j = a} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [typedShock_apply _ _ hms]
  refine sum_eq_zero fun s _ => ?_
  have h := gumbel_noTies hκ (ι := Fin 3) i j hij (a - favour c s i + favour c s j)
  have e : {ε : Fin 3 → ℝ | (fun j => ε j + favour c s j) ∈ {ε : Fin 3 → ℝ | ε i - ε j = a}}
      = {ε | ε i - ε j = a - favour c s i + favour c s j} := by
    ext ε; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [e]
  unfold iid
  rw [h, mul_zero]

/-- The choice law averages the logit laws of the three types. -/
lemma arum_typedShock (hκ : 0 < κ) (c : ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    arum (typedShock κ c) v j = (∑ s, logit κ (fun i => v i + favour c s i) j) / 3 := by
  have := gumbel_prob κ
  have : IsProbabilityMeasure (iid (gumbel κ)) := by unfold iid; infer_instance
  have hms : MeasurableSet {ε : Fin 3 → ℝ | ∀ i, v i + ε i ≤ v j + ε j} := measurableSet_best v j
  have hg : ∀ s, logit κ (fun i => v i + favour c s i) j
      = (iid (gumbel κ)).real {ε | (fun j => ε j + favour c s j)
        ∈ {ε : Fin 3 → ℝ | ∀ i, v i + ε i ≤ v j + ε j}} := by
    intro s
    rw [← choiceLaw_gumbel hκ 2]
    unfold choiceLaw iid
    congr 1; ext ε
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    constructor <;> intro h <;> linarith
  simp only [hg]
  rw [← choiceLaw_fin3]
  unfold choiceLaw
  rw [measureReal_def, typedShock_apply _ _ hms,
    ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, measureReal_def]
  rw [← mul_sum]; ring

lemma logit_mono {v v' : Fin 3 → ℝ} {j : Fin 3} (hκ : 0 ≤ κ) (h1 : v j ≤ v' j)
    (h2 : ∀ i, i ≠ j → v i = v' i) : logit κ v j ≤ logit κ v' j := by
  unfold logit
  have p1 : 0 < ∑ i, Real.exp (κ * v i) := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have p2 : 0 < ∑ i, Real.exp (κ * v' i) := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  rw [div_le_div_iff₀ p1 p2, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases eq_or_ne i j with rfl | hne
  · rw [mul_comm]
  · rw [h2 i hne]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hκ)) (Real.exp_pos _).le

lemma logit_continuous (κ : ℝ) (j : Fin 3) : Continuous fun v : Fin 3 → ℝ => logit κ v j := by
  have h : (fun v : Fin 3 → ℝ => logit κ v j)
      = fun v => Real.exp (κ * v j) / ∑ i, Real.exp (κ * v i) := rfl
  rw [h]
  exact Continuous.div (f := fun v : Fin 3 → ℝ => Real.exp (κ * v j))
    (g := fun v : Fin 3 → ℝ => ∑ i, Real.exp (κ * v i)) (by fun_prop)
    (continuous_finsetSum _ fun i _ => by fun_prop) fun v =>
      (sum_pos (fun i _ => Real.exp_pos (κ * v i)) univ_nonempty).ne'

lemma logit_shift (κ : ℝ) (v : Fin 3 → ℝ) (a : ℝ) (j : Fin 3) :
    logit κ (fun i => v i + a) j = logit κ v j := by
  unfold logit
  have : ∀ i, Real.exp (κ * (v i + a)) = Real.exp (κ * a) * Real.exp (κ * v i) := fun i => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [this]
  rw [← mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

lemma logit_perm (κ : ℝ) (v : Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    logit κ (fun i => v (τ i)) j = logit κ v (τ j) := by
  unfold logit
  rw [Equiv.sum_comp τ fun i => Real.exp (κ * v i)]

lemma typed_exchangeable (hκ : 0 < κ) (c : ℝ) : ExchangeableNoise (arum (typedShock κ c)) where
  pos v j := by
    rw [arum_typedShock hκ]
    exact div_pos (sum_pos (fun s _ => logit_pos _ _ _) univ_nonempty) (by norm_num)
  sum_one v := by
    simp only [arum_typedShock hκ]
    rw [← sum_div, sum_comm]
    simp only [logit_sum]
    simp
  cont j := by
    have : (fun v => arum (typedShock κ c) v j)
        = fun v => (∑ s, logit κ (fun i => v i + favour c s i) j) / 3 :=
      funext fun v => arum_typedShock hκ c v j
    rw [this]
    exact Continuous.div_const (continuous_finsetSum _ fun s _ =>
      (logit_continuous κ j).comp (f := fun (v : Fin 3 → ℝ) i => v i + favour c s i) (by fun_prop)) _
  shift v a j := by
    have h : ∀ s, logit κ (fun i => v i + a + favour c s i) j
        = logit κ (fun i => v i + favour c s i) j := fun s => by
      have e : (fun i => v i + a + favour c s i) = fun i => (v i + favour c s i) + a := by
        funext i; ring
      rw [e]; exact logit_shift κ (fun i => v i + favour c s i) a j
    rw [arum_typedShock hκ, arum_typedShock hκ]
    simp only [h]
  exch τ v j := by
    have h : ∀ s, logit κ (fun i => v (τ i) + favour c s i) j
        = logit κ (fun i => v i + favour c (τ s) i) (τ j) := fun s => by
      have e : (fun i => v (τ i) + favour c s i)
          = fun i => (fun k => v k + favour c (τ s) k) (τ i) := by
        funext i; unfold favour; simp only [τ.injective.eq_iff]
      rw [e]; exact logit_perm κ (fun i => v i + favour c (τ s) i) τ j
    rw [arum_typedShock hκ, arum_typedShock hκ]
    simp only [h]
    rw [Equiv.sum_comp τ fun s => logit κ (fun i => v i + favour c s i) (τ j)]
  mono v v' j h1 h2 := by
    rw [arum_typedShock hκ, arum_typedShock hκ]
    refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (by norm_num)
    exact logit_mono hκ.le (by linarith) fun i hi => by rw [h2 i hi]

/-- If the averaged odds of the first two alternatives did not depend on the third one, the auxiliary
quantity `(k - 1) g` would be constant. -/
lemma odds_core {t r x R : ℝ} (ht : 0 < t) (hr : 0 < r) (hx : 0 < x)
    (h : r * (t / (t * r + 1 + x) + 1 / (r + t + x) + 1 / (r + 1 + t * x))
      = R * (1 / (t * r + 1 + x) + t / (r + t + x) + 1 / (r + 1 + t * x))) :
    (R - r) * ((r + t + x) + t * (t * r + 1 + x)
      + (t * r + 1 + x) * (r + t + x) / (r + 1 + t * x)) = -(r * (t - 1) ^ 2 * (r - 1)) := by
  have h1 : 0 < t * r + 1 + x := by positivity
  have h2 : 0 < r + t + x := by positivity
  have h3 : 0 < r + 1 + t * x := by positivity
  field_simp at h ⊢
  linear_combination (-1 : ℝ) * h

theorem typed_not_logit (hκ : 0 < κ) (hc : 0 < c) :
    ¬ ∃ κ', 0 ≤ κ' ∧ arum (typedShock κ c) = logit κ' := by
  rintro ⟨κ', -, h⟩
  set t := Real.exp (κ * c) with ht
  have ht1 : 1 < t := Real.one_lt_exp_iff.2 (mul_pos hκ hc)
  have ht0 : 0 < t := by linarith
  set R := Real.exp κ' with hR
  set r := Real.exp κ with hr
  have hr1 : 1 < r := Real.one_lt_exp_iff.2 hκ
  have hr0 : 0 < r := by linarith
  -- odds of the first two alternatives at values `(1, 0, log x / κ)`
  have key : ∀ x, 0 < x → r * (t / (t * r + 1 + x) + 1 / (r + t + x) + 1 / (r + 1 + t * x))
      = R * (1 / (t * r + 1 + x) + t / (r + t + x) + 1 / (r + 1 + t * x)) := by
    intro x hx
    set v : Fin 3 → ℝ := ![1, 0, Real.log x / κ] with hv
    have h0 := congrFun (congrFun h v) 0
    have h1 := congrFun (congrFun h v) 1
    rw [arum_typedShock hκ] at h0 h1
    have ex : Real.exp (κ * (Real.log x / κ)) = x := by
      rw [mul_div_cancel₀ _ hκ.ne', Real.exp_log hx]
    have ext : Real.exp (κ * (Real.log x / κ + c)) = t * x := by
      rw [mul_add, Real.exp_add, ex, mul_comm]
    have er : Real.exp (κ * (1 + c)) = t * r := by
      rw [mul_add, mul_one, Real.exp_add, mul_comm]
    simp only [logit, favour, Fin.sum_univ_three, hv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1
    norm_num [ex, ext, er] at h0 h1
    rw [← ht, ← hr] at h0 h1
    set S := R + 1 + Real.exp (κ' * (Real.log x / κ)) with hS
    have hS0 : 0 < S := by positivity
    have e0 : (t * r / (t * r + 1 + x) + r / (r + t + x) + r / (r + 1 + t * x)) = 3 * (R / S) := by
      rw [← h0]; ring
    have e1 : (1 / (t * r + 1 + x) + t / (r + t + x) + 1 / (r + 1 + t * x)) = 3 * (1 / S) := by
      rw [one_div S, ← h1]; ring
    rw [e1]
    have : R * (3 * (1 / S)) = 3 * (R / S) := by ring
    rw [this, ← e0]; ring
  -- compare `x = 1` with a large `x`
  set G : ℝ → ℝ := fun x => (r + t + x) + t * (t * r + 1 + x)
      + (t * r + 1 + x) * (r + t + x) / (r + 1 + t * x) with hG
  have hG1 : ∀ x, 0 < x → (R - r) * G x = -(r * (t - 1) ^ 2 * (r - 1)) := fun x hx =>
    odds_core ht0 hr0 hx (key x hx)
  set B := (t * r + 1 + 1) * (r + t + 1) / (r + 1 + t * 1) with hB
  have hB0 : 0 < B := by positivity
  have h1 := hG1 1 one_pos
  have h2 := hG1 (1 + B) (by linarith)
  have hne : R - r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    have : 0 < r * (t - 1) ^ 2 * (r - 1) :=
      mul_pos (mul_pos hr0 (pow_pos (sub_pos.2 ht1) 2)) (sub_pos.2 hr1)
    linarith
  have h3 : G 1 = G (1 + B) := mul_left_cancel₀ hne (h1.trans h2.symm)
  have h4 : 0 < (t * r + 1 + (1 + B)) * (r + t + (1 + B)) / (r + 1 + t * (1 + B)) := by positivity
  simp only [hG] at h3
  rw [← hB] at h3
  nlinarith [mul_pos ht0 hB0]

/-- **Private information about continuation values.** Take `0 < β < δ`, any logit scale `κ > 0` and
any `c > 0`, however small. There is one two-period economy with endogenous default and positive
consumption with the following property. If the government privately knows which debt level carries
the extra continuation payoff `c`, the auction has three equilibria for every CRRA and every CARA
coefficient below some `ε > 0`. Without that private information the equilibrium of the same economy
exists and is unique for all small CRRA coefficients. -/
theorem private_continuation {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) (hκ : 0 < κ) (hc : 0 < c) :
    ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.Regular ∧
      SmallRiskUnique T (Measure.pi fun _ : Fin 3 => gumbel κ) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ThreeAuctionEquilibria T (typedShock κ c) (crra γ) T.rule ∧
        ThreeAuctionEquilibria T (typedShock κ c) (cara γ) T.rule := by
  have := typedShock_prob κ c
  obtain ⟨T, h1, h2, -, -, -, h5, h6, h7, h8, h⟩ := endogenous_multiplicity
    (typedShock_noTies hκ c) (typed_exchangeable hκ c) (typed_not_logit hκ hc) hβ hβδ
  have hT : T.Regular := ⟨h5, h6, h7, h8⟩
  exact ⟨T, h1, h2, hT, (gumbel_crra hT hκ).1, h⟩

end

end OR02
