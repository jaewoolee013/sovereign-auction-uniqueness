import OR01Ratio

/-!
# O-R01, one auction with three debt levels

Debt levels `0, n1, n1 + n2`, no debt due today. The only bid that matters and is not pinned
down is the one for the first increment, `q2 + (q1 - q2) * ρ`, where `ρ` is the probability of
the medium debt level given that some debt is issued.
-/

open Finset

namespace OR01

/-- Data of a three-point auction. `w` are discounted continuation values of the government and
`q` discounted values of one unit of debt. -/
structure Three where
  n1 : ℝ
  n2 : ℝ
  hn1 : 0 < n1
  hn2 : 0 < n2
  y : ℝ
  w : Fin 3 → ℝ
  q : Fin 3 → ℝ
  β : ℝ
  hβ : 0 < β
  δ : ℝ
  hδ : 0 < δ

namespace Three

variable (T : Three)

noncomputable def eco : Economy (Fin 3) Unit Unit where
  debt := ![0, T.n1, T.n1 + T.n2]
  debt_mono := by
    have h1 := T.hn1; have h2 := T.hn2
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [h1, h2]
  b0 := 0
  lam := 1
  y := T.y
  g := fun _ => 0
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_sum := by simp
  β := T.β
  δ := T.δ
  δ_pos := T.hδ
  prS := fun _ => 1
  prS_nonneg := fun _ => zero_le_one
  prS_sum := by simp
  V := fun _ j => T.w j / T.β
  Q := fun _ j => T.q j / T.δ

lemma resid : T.eco.resid = 0 := by simp [Economy.resid, eco]

lemma βEV (j : Fin 3) : T.eco.β * T.eco.EV j = T.w j := by
  simp only [Economy.EV, eco, univ_unique, sum_const, card_singleton, one_smul, one_mul]
  field_simp [T.hβ.ne']

lemma δEQ (j : Fin 3) : T.eco.δ * T.eco.EQ j = T.q j := by
  simp only [Economy.EQ, eco, univ_unique, sum_const, card_singleton, one_smul, one_mul]
  field_simp [T.hδ.ne']

lemma issue (j : Fin 3) : T.eco.resid ≤ T.eco.debt j := by
  rw [resid]
  have h1 := T.hn1; have h2 := T.hn2
  fin_cases j
  · simp [eco]
  · simp [eco, h1.le]
  · simp [eco]; positivity

lemma accept0 : T.eco.accept 0 = {0, 1, 2} := by
  unfold Economy.accept; rw [ite_eq_left (T.issue 0)]; decide

lemma accept1 : T.eco.accept 1 = {1, 2} := by
  unfold Economy.accept; rw [ite_eq_left (T.issue 1)]; decide

lemma accept2 : T.eco.accept 2 = {2} := by
  unfold Economy.accept; rw [ite_eq_left (T.issue 2)]; decide

lemma inc0 : T.eco.inc 0 = 0 := by
  unfold Economy.inc
  rw [ite_eq_left (T.issue 0), show univ.filter (fun j : Fin 3 => j < 0) = ∅ by decide, fold_empty,
    resid]
  simp [eco]

lemma inc1 : T.eco.inc 1 = T.n1 := by
  unfold Economy.inc
  rw [ite_eq_left (T.issue 1), show univ.filter (fun j : Fin 3 => j < 1) = {0} by decide,
    fold_singleton, resid]
  simp [eco]

lemma inc2 : T.eco.inc 2 = T.n2 := by
  have h1 := T.hn1
  unfold Economy.inc
  rw [ite_eq_left (T.issue 2), show univ.filter (fun j : Fin 3 => j < 2) = {0, 1} by decide,
    fold_insert (by decide), fold_singleton, resid]
  simp [eco, h1.le]

lemma revenue0 (p : Fin 3 → ℝ) : T.eco.revenue p 0 = 0 := by
  unfold Economy.revenue
  rw [sum_filter, Fin.sum_univ_three, accept0, accept1, accept2, inc0]
  simp

lemma revenue1 (p : Fin 3 → ℝ) : T.eco.revenue p 1 = p 1 * T.n1 := by
  unfold Economy.revenue
  rw [sum_filter, Fin.sum_univ_three, accept0, accept1, accept2, inc0, inc1]
  simp

lemma revenue2 (p : Fin 3 → ℝ) : T.eco.revenue p 2 = p 1 * T.n1 + p 2 * T.n2 := by
  unfold Economy.revenue
  rw [sum_filter, Fin.sum_univ_three, accept0, accept1, accept2, inc0, inc1, inc2]
  simp

lemma cons_eq (p : Fin 3 → ℝ) (x : Unit) (j : Fin 3) :
    T.eco.cons p x j = T.y + ![0, p 1 * T.n1, p 1 * T.n1 + p 2 * T.n2] j := by
  have : T.eco.y - T.eco.g x - T.eco.b0 = T.y := by simp [eco]
  unfold Economy.cons
  rw [this]
  fin_cases j
  · simp [revenue0]
  · simp [revenue1]
  · simp [revenue2]

/-- Fundamental values when the first increment trades at `q2 + (q1 - q2) ρ`. -/
noncomputable def values (u : ℝ → ℝ) (ρ : ℝ) : Fin 3 → ℝ :=
  ![u T.y + T.w 0,
    u (T.y + (T.q 2 + (T.q 1 - T.q 2) * ρ) * T.n1) + T.w 1,
    u (T.y + ((T.q 2 + (T.q 1 - T.q 2) * ρ) * T.n1 + T.q 2 * T.n2)) + T.w 2]

/-- Probability of the medium debt level given that debt is issued. -/
noncomputable def share (P : ChoiceLaw (Fin 3)) (v : Fin 3 → ℝ) : ℝ := P v 1 / (P v 1 + P v 2)

lemma val_eq (u : ℝ → ℝ) (p : Fin 3 → ℝ) (ρ : ℝ) (h1 : p 1 = T.q 2 + (T.q 1 - T.q 2) * ρ)
    (h2 : p 2 = T.q 2) (x : Unit) : T.eco.val u p x = T.values u ρ := by
  funext j
  unfold Economy.val values
  rw [T.βEV, T.cons_eq, h1, h2]
  fin_cases j <;> simp

/-- Every fixed point of the share map is an equilibrium. -/
theorem equilibrium_of_share {P : ChoiceLaw (Fin 3)} (hP : ∀ v j, 0 < P v j) (u : ℝ → ℝ) {ρ : ℝ}
    (hρ : share P (T.values u ρ) = ρ) :
    ∃ e : (Fin 3 → ℝ) × (Unit → Fin 3 → ℝ), IsEquilibrium T.eco P u e.1 e.2 ∧
      e.1 1 = T.q 2 + (T.q 1 - T.q 2) * ρ := by
  set v := T.values u ρ with hv
  set p : Fin 3 → ℝ := ![(P v 0 * T.q 0 + P v 1 * T.q 1 + P v 2 * T.q 2) / (P v 0 + P v 1 + P v 2),
    T.q 2 + (T.q 1 - T.q 2) * ρ, T.q 2] with hp
  have hval : ∀ x, T.eco.val u p x = v := fun x => T.val_eq u p ρ (by simp [hp]) (by simp [hp]) x
  refine ⟨(p, fun _ => P v), ⟨fun x j => by simp only [hval], fun k => ?_⟩, by simp [hp]⟩
  have hμ : ∀ x, T.eco.μ x = 1 := fun _ => rfl
  have h0 := hP v 0; have h1 := hP v 1; have h2 := hP v 2
  have hδQ : T.eco.δ * ∑ x, T.eco.μ x * ∑ j ∈ T.eco.accept k, P v j * T.eco.EQ j
      = ∑ j ∈ T.eco.accept k, P v j * T.q j := by
    simp only [univ_unique, sum_singleton, hμ, one_mul, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← T.δEQ j]; ring
  simp only
  rw [hδQ]
  simp only [univ_unique, sum_singleton, hμ, one_mul]
  unfold share at hρ
  rw [div_eq_iff (by positivity)] at hρ
  fin_cases k
  · simp only [Fin.zero_eta, accept0]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    simp only [hp, Matrix.cons_val_zero]
    field_simp
    ring
  · simp only [Fin.mk_one, accept1]
    rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton]
    simp only [hp, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (T.q 1 - T.q 2) * (-hρ)
  · simp only [Fin.reduceFinMk, accept2, sum_singleton]
    simp only [hp, Matrix.cons_val]
    ring

lemma share_mem {P : ChoiceLaw (Fin 3)} (hP : ∀ v j, 0 < P v j) (v : Fin 3 → ℝ) :
    0 < share P v ∧ share P v < 1 := by
  have h1 := hP v 1; have h2 := hP v 2
  unfold share
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

lemma continuous_share {P : ChoiceLaw (Fin 3)} (hP : ∀ v j, 0 < P v j)
    (hc : ∀ j, Continuous fun v => P v j) : Continuous (share P) :=
  (hc 1).div ((hc 1).add (hc 2)) fun v => (add_pos (hP v 1) (hP v 2)).ne'

/-- Three crossings of the diagonal give three equilibria with different bids. -/
theorem three_equilibria {P : ChoiceLaw (Fin 3)} (hP : ∀ v j, 0 < P v j) {u : ℝ → ℝ}
    (hq : T.q 1 ≠ T.q 2) (hcont : ContinuousOn (fun ρ => share P (T.values u ρ)) (Set.Icc 0 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (h1 : share P (T.values u a) < a) (h2 : b < share P (T.values u b)) :
    ∃ e₁ e₂ e₃ : (Fin 3 → ℝ) × (Unit → Fin 3 → ℝ),
      IsEquilibrium T.eco P u e₁.1 e₁.2 ∧ IsEquilibrium T.eco P u e₂.1 e₂.2 ∧
      IsEquilibrium T.eco P u e₃.1 e₃.2 ∧ e₁.1 1 ≠ e₂.1 1 ∧ e₂.1 1 ≠ e₃.1 1 ∧ e₁.1 1 ≠ e₃.1 1 := by
  set F : ℝ → ℝ := fun ρ => share P (T.values u ρ) - ρ with hF
  have hFc : ContinuousOn F (Set.Icc 0 1) := hcont.sub continuousOn_id
  have f0 : 0 < F 0 := by simp only [hF, sub_zero]; exact (share_mem hP _).1
  have f1 : F 1 < 0 := by simp only [hF]; linarith [(share_mem hP (T.values u 1)).2]
  have fa : F a < 0 := by simp only [hF]; linarith
  have fb : 0 < F b := by simp only [hF]; linarith
  obtain ⟨r1, ⟨r1a, r1b⟩, r1c⟩ := intermediate_value_Ioo' ha.le
    (hFc.mono (Set.Icc_subset_Icc le_rfl (by linarith))) ⟨fa, f0⟩
  obtain ⟨r2, ⟨r2a, r2b⟩, r2c⟩ := intermediate_value_Ioo hab.le
    (hFc.mono (Set.Icc_subset_Icc ha.le hb.le)) ⟨fa, fb⟩
  obtain ⟨r3, ⟨r3a, r3b⟩, r3c⟩ := intermediate_value_Ioo' hb.le
    (hFc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) ⟨f1, fb⟩
  obtain ⟨e₁, he₁, k1⟩ := T.equilibrium_of_share hP u (sub_eq_zero.1 r1c)
  obtain ⟨e₂, he₂, k2⟩ := T.equilibrium_of_share hP u (sub_eq_zero.1 r2c)
  obtain ⟨e₃, he₃, k3⟩ := T.equilibrium_of_share hP u (sub_eq_zero.1 r3c)
  have hne : T.q 1 - T.q 2 ≠ 0 := sub_ne_zero.2 hq
  refine ⟨e₁, e₂, e₃, he₁, he₂, he₃, ?_, ?_, ?_⟩
  · rw [k1, k2]; intro h; have := mul_left_cancel₀ hne (add_left_cancel h); linarith
  · rw [k2, k3]; intro h; have := mul_left_cancel₀ hne (add_left_cancel h); linarith
  · rw [k1, k3]; intro h; have := mul_left_cancel₀ hne (add_left_cancel h); linarith

end Three

end OR01
