import OR01Two

/-!
# O-R01, when consumption may not be negative

If a debt level that would leave negative consumption cannot be chosen, the feasible set depends
on the bids. Then logit noise and risk neutrality do not give uniqueness.
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

/-- Conditional equilibrium with the constraint `0 ≤ c`: the government chooses by logit among the
debt levels that leave nonnegative consumption at the bids `p`. -/
structure IsConstrainedEquilibrium (E : Economy ι X S) (κ : ℝ) (u : ℝ → ℝ)
    (p : ι → ℝ) (π : X → ι → ℝ) : Prop where
  feasible : ∀ x, ∃ j, 0 ≤ E.cons p x j
  policy : ∀ x j, π x j = if 0 ≤ E.cons p x j then
    Real.exp (κ * E.val u p x j)
      / ∑ i ∈ univ.filter (fun i => 0 ≤ E.cons p x i), Real.exp (κ * E.val u p x i) else 0
  zero_profit : ∀ k,
    p k * (∑ x, E.μ x * ∑ j ∈ E.accept k, π x j) =
      E.δ * ∑ x, E.μ x * ∑ j ∈ E.accept k, π x j * E.EQ j

lemma IsEquilibrium.constrained {E : Economy ι X S} {κ : ℝ} {u : ℝ → ℝ} {p : ι → ℝ}
    {π : X → ι → ℝ} (h : IsEquilibrium E (logit κ) u p π) [Nonempty ι]
    (hc : ∀ x j, 0 ≤ E.cons p x j) : IsConstrainedEquilibrium E κ u p π where
  feasible := fun x => ⟨Classical.arbitrary ι, hc x _⟩
  policy := fun x j => by
    rw [h.policy, ite_eq_left (hc x j)]
    have : univ.filter (fun i => 0 ≤ E.cons p x i) = univ := by
      ext i; simp [hc x i]
    rw [this]; rfl
  zero_profit := h.zero_profit

namespace Two

/-- Income 3/8, debt due 1, two blocks of size 1, discounted unit values 1 and 1/2. Without
market access the government cannot pay. -/
noncomputable def rollover (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) : Two where
  n0 := 1
  n1 := 1
  hn0 := one_pos
  hn1 := one_pos
  due := 1
  y := -5 / 8
  ω := -1 / 2
  q0 := 1
  q1 := 1 / 2
  β := β
  hβ := hβ
  δ := δ
  hδ := hδ

variable {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)

/-- The pessimistic equilibrium: both blocks trade at the low price, the low debt level is not
affordable, the government always issues the high level. It exists for every utility function. -/
lemma pessimistic (κ : ℝ) (u : ℝ → ℝ) :
    IsConstrainedEquilibrium (rollover β δ hβ hδ).eco κ u (fun _ => 1 / 2)
      (fun _ => ![0, 1]) := by
  set T := rollover β δ hβ hδ with hT
  have c0 : ∀ x, T.eco.cons (fun _ => 1 / 2) x 0 = -1 / 8 := fun x => by
    rw [T.cons0]; norm_num [hT, rollover]
  have c1 : ∀ x, T.eco.cons (fun _ => 1 / 2) x 1 = 3 / 8 := fun x => by
    rw [T.cons1]; norm_num [hT, rollover]
  have hf : ∀ x, univ.filter (fun i => 0 ≤ T.eco.cons (fun _ => 1 / 2) x i) = {1} := fun x => by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, mem_filter, mem_univ, true_and, c0]; norm_num
    · simp only [Fin.mk_one, mem_filter, mem_univ, true_and, c1]; norm_num
  have hμ : ∀ x, T.eco.μ x = 1 := fun _ => rfl
  refine ⟨fun x => ⟨1, by rw [c1]; norm_num⟩, fun x j => ?_, fun k => ?_⟩
  · rw [hf]
    fin_cases j
    · simp only [Fin.zero_eta, c0]; norm_num
    · simp only [Fin.mk_one, c1, sum_singleton]
      rw [div_self (Real.exp_pos _).ne']; norm_num
  · have hq : T.eco.δ * T.eco.EQ 1 = 1 / 2 := T.δEQ1
    simp only [univ_unique, sum_singleton, hμ, one_mul]
    fin_cases k
    · simp only [Fin.zero_eta, T.accept0]
      rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton]
      simp [hq]
    · simp only [Fin.mk_one, T.accept1, sum_singleton]
      simp [hq]

/-- **The consumption constraint breaks the conjecture.** One fixed economy with logit noise of any
scale: for every CRRA coefficient in `[0, ε)`, zero included, a pessimistic and an optimistic
equilibrium coexist. In the optimistic one every debt level leaves positive consumption. -/
theorem constrained_multiplicity {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃ e₁ e₂ : (Fin 2 → ℝ) × (Unit → Fin 2 → ℝ),
        IsConstrainedEquilibrium (rollover β δ hβ hδ).eco κ (crra γ) e₁.1 e₁.2 ∧
        IsConstrainedEquilibrium (rollover β δ hβ hδ).eco κ (crra γ) e₂.1 e₂.2 ∧
        e₁.1 0 < e₂.1 0 ∧ (rollover β δ hβ hδ).eco.cons e₁.1 () 0 < 0 ∧
        ∀ j, 0 < (rollover β δ hβ hδ).eco.cons e₂.1 () j := by
  set T := rollover β δ hβ hδ with hT
  have hlog : 0 < Real.log (5 / 3) := Real.log_pos (by norm_num)
  obtain ⟨ε, hε, h⟩ := crra_linearLimit (a := 1 / 16) (b := 1) (by norm_num)
    (Real.log (5 / 3) / (κ + 1)) (by positivity)
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hN := h γ g0 g1
  have hlow : ∀ s, T.low s = -1 / 8 + s / 2 := fun s => by
    simp only [low, hT, rollover]; ring
  have hmem : ∀ s ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), T.low s ∈ Set.Icc (1 / 16 : ℝ) 1 ∧
      T.low s + T.q1 * T.n1 ∈ Set.Icc (1 / 16 : ℝ) 1 := by
    rintro s ⟨s1, s2⟩
    rw [hlow]
    have : T.q1 * T.n1 = 1 / 2 := by simp [hT, rollover]
    rw [this]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hgain : ∀ s ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), |κ * T.gain (crra γ) s| < Real.log (5 / 3) := by
    intro s hs
    have h1 := hN _ (hmem s hs).1 _ (hmem s hs).2
    have h2 : T.q1 * T.n1 = 1 / 2 := by simp [hT, rollover]
    have h3 : T.ω = -1 / 2 := rfl
    have h4 : T.gain (crra γ) s = Economy.bend (crra γ) 1 (T.low s)
        - Economy.bend (crra γ) 1 (T.low s + T.q1 * T.n1) := by
      unfold gain Economy.bend; rw [h3, h2]; ring
    rw [h4, abs_mul, abs_of_nonneg hκ]
    have h5 : |T.low s - (T.low s + T.q1 * T.n1)| = 1 / 2 := by
      rw [h2, sub_add_cancel_left, abs_neg]; norm_num
    rw [h5] at h1
    calc κ * _ ≤ κ * (Real.log (5 / 3) / (κ + 1) * (1 / 2)) := mul_le_mul_of_nonneg_left h1 hκ
      _ = Real.log (5 / 3) * (κ / (κ + 1)) / 2 := by ring
      _ < Real.log (5 / 3) := by
        have : κ / (κ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
  have hlc : Continuous T.low := by unfold low; fun_prop
  have hUc := hN.continuousOn (by positivity)
  have hcont : ContinuousOn (fun s => κ * T.gain (crra γ) s - Real.log (s / (1 - s)))
      (Set.Icc (3 / 8) (5 / 8)) := by
    refine ContinuousOn.sub (continuousOn_const.mul (((hUc.comp hlc.continuousOn
      fun s hs => (hmem s hs).1).sub (hUc.comp (hlc.add continuous_const).continuousOn
      fun s hs => (hmem s hs).2)).sub continuousOn_const)) fun s hs => ?_
    have s0 : 0 < s := by linarith [hs.1]
    have s1 : 0 < 1 - s := by linarith [hs.2]
    exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) s1.ne').log
      (div_pos s0 s1).ne').continuousWithinAt
  have hl1 : Real.log (3 / 8 / (1 - 3 / 8)) = -Real.log (5 / 3) := by
    rw [← Real.log_inv]; norm_num
  have hl2 : Real.log (5 / 8 / (1 - 5 / 8)) = Real.log (5 / 3) := by norm_num
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ from
      ⟨by rw [hl2]; linarith [(abs_lt.1 (hgain (5 / 8) ⟨by norm_num, le_rfl⟩)).2],
       by rw [hl1]; linarith [(abs_lt.1 (hgain (3 / 8) ⟨le_rfl, by norm_num⟩)).1]⟩)
  obtain ⟨e, he, hp0⟩ := T.equilibrium_of_root (by linarith [hs.1]) (by linarith [hs.2])
    (sub_eq_zero.1 hs0)
  obtain ⟨t, -, -, -, hp⟩ := T.root_of_equilibrium he
  have hp0' : e.1 0 = 1 / 2 + s / 2 := by
    rw [hp0]; simp only [hT, rollover]; ring
  have hp1 : e.1 1 = 1 / 2 := by rw [hp]; simp [hT, rollover]
  have hc0 : ∀ x, 0 < T.eco.cons e.1 x 0 := fun x => by
    rw [T.cons0, hp0']; simp only [hT, rollover]; linarith [hs.1]
  have hc1 : ∀ x, 0 < T.eco.cons e.1 x 1 := fun x => by
    rw [T.cons1, hp0', hp1]; simp only [hT, rollover]; linarith [hs.1]
  have hcp : ∀ x j, 0 < T.eco.cons e.1 x j := fun x j => by
    fin_cases j
    · exact hc0 x
    · exact hc1 x
  refine ⟨(fun _ => 1 / 2, fun _ => ![0, 1]), e, pessimistic hβ hδ κ _,
    he.constrained fun x j => (hcp x j).le, ?_, ?_, hcp ()⟩
  · simp only [hp0']; linarith [hs.1]
  · rw [T.cons0]; norm_num [hT, rollover]

end Two

end OR01
