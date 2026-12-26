import OR01Main

/-!
# O-R01, weak risk aversion: CRRA, CARA and general families

`Economy.priceBox` contains every bid schedule that can satisfy the zero profit condition.
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

namespace Economy

/-- Bid schedules between the discounted worst and best value of a unit of debt. -/
def priceBox (E : Economy ι X S) : Set (ι → ℝ) :=
  {p | ∀ k, (∃ i, E.δ * E.EQ i ≤ p k) ∧ ∃ i, p k ≤ E.δ * E.EQ i}

/-- Every equilibrium bid schedule lies in the price box (any positive choice law). -/
lemma mem_priceBox (E : Economy ι X S) {P : ChoiceLaw ι} (hP : ∀ v j, 0 < P v j) {u : ℝ → ℝ}
    {p : ι → ℝ} {π : X → ι → ℝ} (h : IsEquilibrium E P u p π) : p ∈ E.priceBox := by
  intro k
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => E.δ * E.EQ i)
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => E.δ * E.EQ i)
  have hp := ((E.isEquilibrium_iff hP u p π).1 h).1
  have := E.bidMap_mem_box hP u p (l := E.δ * E.EQ i) (D := E.δ * E.EQ j - E.δ * E.EQ i)
    (fun a => ⟨hi a, by linarith [hj a]⟩) k (Set.mem_univ k)
  rw [← hp] at this
  exact ⟨⟨i, this.1⟩, ⟨j, by linarith [this.2]⟩⟩

lemma exists_box [Nonempty ι] (E : Economy ι X S) : ∃ l D, 0 ≤ D ∧
    (∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) ∧ (box l D : Set (ι → ℝ)) = E.priceBox := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => E.δ * E.EQ i)
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => E.δ * E.EQ i)
  refine ⟨E.δ * E.EQ i, E.δ * E.EQ j - E.δ * E.EQ i, by linarith [hi j],
    fun a => ⟨hi a, by linarith [hj a]⟩, ?_⟩
  ext p
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, priceBox]
  constructor
  · exact fun h k => ⟨⟨i, (h k).1⟩, ⟨j, by linarith [(h k).2]⟩⟩
  · rintro h k
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h k
    exact ⟨(hi a).trans ha, by linarith [hj b]⟩

/-- If consumption is positive at all bids in the price box, it stays in a compact interval of
positive numbers. -/
lemma exists_cons_interval [Nonempty ι] (E : Economy ι X S)
    (hpos : ∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) :
    ∃ lo hi, 0 < lo ∧ lo ≤ hi ∧ ∀ p ∈ E.priceBox, ∀ x j, E.cons p x j ∈ Set.Icc lo hi := by
  obtain ⟨l, D, _, hQ, hb⟩ := E.exists_box
  have hc : IsCompact E.priceBox := by
    rw [← hb]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hne : E.priceBox.Nonempty := by
    rw [← hb]; exact ⟨fun j => E.δ * E.EQ j, fun j _ => hQ j⟩
  have := E.nonempty_X
  have hcont : ∀ z : X × ι, Continuous fun p : ι → ℝ => E.cons p z.1 z.2 := fun z =>
    continuous_const.add (E.continuous_revenue z.2)
  have h1 : ∀ z : X × ι, ∃ a b, 0 < a ∧ ∀ p ∈ E.priceBox, a ≤ E.cons p z.1 z.2
      ∧ E.cons p z.1 z.2 ≤ b := fun z => by
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne (hcont z).continuousOn
    obtain ⟨q, _, hmax⟩ := hc.exists_isMaxOn hne (hcont z).continuousOn
    exact ⟨_, _, hpos p hp z.1 z.2, fun r hr => ⟨hmin hr, hmax hr⟩⟩
  choose a b ha hab using h1
  obtain ⟨z0, hz0⟩ := Finite.exists_min a
  obtain ⟨z1, hz1⟩ := Finite.exists_max b
  obtain ⟨p, hp⟩ := hne
  refine ⟨a z0, b z1, ha z0, ?_, fun p hp x j => ?_⟩
  · exact ((hz0 z1).trans (hab z1 p hp).1).trans (hab z1 p hp).2
  · exact ⟨(hz0 (x, j)).trans (hab (x, j) p hp).1, (hab (x, j) p hp).2.trans (hz1 (x, j))⟩

end Economy

/-- A family of utility functions indexed by risk aversion `γ` that becomes linear with slope `m`
on `C` as `γ` goes to zero. -/
def LinearLimit (U : ℝ → ℝ → ℝ) (m : ℝ) (C : Set ℝ) : Prop :=
  ∀ η > 0, ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → Economy.NearLinear (U γ) m η C

/-- **Theorem A, one economy.** For every economy with logit noise there is a positive level of
risk aversion below which there is exactly one equilibrium. -/
theorem existsUnique_small_risk_aversion [Nonempty ι] (E : Economy ι X S) {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) {U : ℝ → ℝ → ℝ} {C : Set ℝ} (hU : LinearLimit U m C)
    (hC : ∀ p ∈ E.priceBox, ∀ x j, E.cons p x j ∈ C) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) (U γ) e.1 e.2 := by
  obtain ⟨l, D, hD, hQ, hb⟩ := E.exists_box
  have := E.nonempty_X
  obtain ⟨z, hz⟩ := Finite.exists_max fun z : X × X => |E.g z.1 - E.g z.2|
  set Γ := |E.g z.1 - E.g z.2| with hΓ
  set A := κ * (4 + κ * m * Γ / 2) * D / 4 * (E.size * Real.exp (κ * m * D / 4 * E.size)) with hA
  have hA0 : 0 ≤ A := by have := E.size_nonneg; have := abs_nonneg (E.g z.1 - E.g z.2); positivity
  obtain ⟨ε, hε, h⟩ := hU (1 / (A + 1)) (by positivity)
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  refine Economy.existsUnique_explicit (E := E) hκ hm (by positivity) (h γ h0 h1)
    (fun x x' => hz (x, x')) hQ (by rw [hb]; exact hC) ?_
  have : κ * (1 / (A + 1)) * (4 + κ * m * Γ / 2) * D / 4
      * (E.size * Real.exp (κ * m * D / 4 * E.size)) = A / (A + 1) := by
    rw [hA]; ring
  rw [this, div_lt_one (by positivity)]
  linarith

lemma nearLinear_of_deriv {u u' : ℝ → ℝ} {m η a b : ℝ}
    (h : ∀ c ∈ Set.Icc a b, HasDerivAt u (u' c) c) (hb : ∀ c ∈ Set.Icc a b, |u' c - m| ≤ η) :
    Economy.NearLinear u m η (Set.Icc a b) := by
  intro c hc c' hc'
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Economy.bend u m) (f' := fun c => u' c - m) (C := η)
    (fun x hx => by
      have h1 := (h x hx).fun_sub ((hasDerivAt_id' x).const_mul m)
      rw [mul_one] at h1
      exact h1.hasDerivWithinAt)
    (fun x hx => by simpa using hb x hx) hc' hc
  simpa using this

/-- Constant relative risk aversion, normalised to `u(1) = 0` and `u'(1) = 1`. -/
noncomputable def crra (γ c : ℝ) : ℝ := if γ = 1 then Real.log c else (c ^ (1 - γ) - 1) / (1 - γ)

/-- Constant absolute risk aversion, normalised to `u(0) = 0` and `u'(0) = 1`. -/
noncomputable def cara (γ c : ℝ) : ℝ := if γ = 0 then c else (1 - Real.exp (-(γ * c))) / γ

lemma crra_zero (c : ℝ) : crra 0 c = c - 1 := by simp [crra]

lemma cara_zero (c : ℝ) : cara 0 c = c := by simp [cara]

lemma hasDerivAt_crra {γ c : ℝ} (hc : 0 < c) : HasDerivAt (crra γ) (c ^ (-γ)) c := by
  unfold crra
  split_ifs with h
  · subst h
    rw [Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have h' : 1 - γ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have := ((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).sub_const 1).div_const (1 - γ)
    convert this using 1
    rw [show (1 - γ - 1 : ℝ) = -γ by ring]
    field_simp

lemma hasDerivAt_cara (γ c : ℝ) : HasDerivAt (cara γ) (Real.exp (-(γ * c))) c := by
  unfold cara
  split_ifs with h
  · subst h; simpa using hasDerivAt_id' c
  · have h1 : HasDerivAt (fun c : ℝ => -(γ * c)) (-γ) c := by
      simpa using ((hasDerivAt_id' c).const_mul γ).fun_neg
    have := (h1.exp.const_sub 1).div_const γ
    convert this using 1
    field_simp

lemma abs_exp_sub_one_le_of_abs_le {t R : ℝ} (h : |t| ≤ R) : |Real.exp t - 1| ≤ Real.exp R - 1 := by
  have h1 := Real.exp_le_exp.2 (abs_le.1 h).2
  have h2 := Real.exp_le_exp.2 (abs_le.1 h).1
  have h3 := Real.add_one_le_exp (R)
  have h4 : 2 ≤ Real.exp R + Real.exp (-R) := by
    have := Real.add_one_le_exp R; have := Real.add_one_le_exp (-R); linarith
  rw [abs_le]; constructor <;> linarith

/-- Explicit distance of CRRA utility from linear utility. -/
lemma crra_nearLinear {γ a b L : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a)
    (hL : ∀ c ∈ Set.Icc a b, |Real.log c| ≤ L) :
    Economy.NearLinear (crra γ) 1 (Real.exp (γ * L) - 1) (Set.Icc a b) := by
  refine nearLinear_of_deriv (fun c hc => hasDerivAt_crra (ha.trans_le hc.1)) fun c hc => ?_
  rw [Real.rpow_def_of_pos (ha.trans_le hc.1)]
  refine abs_exp_sub_one_le_of_abs_le ?_
  rw [abs_mul, abs_neg, abs_of_nonneg hγ, mul_comm]
  exact mul_le_mul_of_nonneg_left (hL c hc) hγ

/-- Explicit distance of CARA utility from linear utility. -/
lemma cara_nearLinear {γ a b L : ℝ} (hγ : 0 ≤ γ) (hL : ∀ c ∈ Set.Icc a b, |c| ≤ L) :
    Economy.NearLinear (cara γ) 1 (Real.exp (γ * L) - 1) (Set.Icc a b) := by
  refine nearLinear_of_deriv (fun c _ => hasDerivAt_cara γ c) fun c hc => ?_
  refine abs_exp_sub_one_le_of_abs_le ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (hL c hc) hγ

lemma exists_small_exp (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → Real.exp (γ * |L|) - 1 ≤ η := by
  refine ⟨Real.log (1 + η) / (|L| + 1), div_pos (Real.log_pos (by linarith)) (by positivity),
    fun γ h0 h1 => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at h1
  have : γ * |L| ≤ Real.log (1 + η) := by nlinarith [abs_nonneg L]
  have := Real.exp_le_exp.2 this
  rw [Real.exp_log (by linarith)] at this
  linarith

lemma nearLinear_mono {u : ℝ → ℝ} {m η η' : ℝ} {C : Set ℝ} (h : Economy.NearLinear u m η C)
    (hη : η ≤ η') : Economy.NearLinear u m η' C := fun c hc c' hc' =>
  (h c hc c' hc').trans (mul_le_mul_of_nonneg_right hη (abs_nonneg _))

lemma crra_linearLimit {a b : ℝ} (ha : 0 < a) : LinearLimit crra 1 (Set.Icc a b) := by
  intro η hη
  obtain ⟨ε, hε, h⟩ := exists_small_exp (|Real.log a| + |Real.log b|) hη
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  refine nearLinear_mono (crra_nearLinear h0 ha fun c hc => ?_) (h γ h0 h1)
  have hc0 := ha.trans_le hc.1
  have h1 := Real.log_le_log ha hc.1
  have h2 := Real.log_le_log hc0 hc.2
  rw [abs_of_nonneg (by positivity : 0 ≤ |Real.log a| + |Real.log b|), abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

lemma cara_linearLimit (a b : ℝ) : LinearLimit cara 1 (Set.Icc a b) := by
  intro η hη
  obtain ⟨ε, hε, h⟩ := exists_small_exp (|a| + |b|) hη
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  refine nearLinear_mono (cara_nearLinear h0 fun c hc => ?_) (h γ h0 h1)
  rw [abs_of_nonneg (by positivity : 0 ≤ |a| + |b|), abs_le]
  constructor
  · linarith [neg_abs_le a, abs_nonneg b, hc.1]
  · linarith [le_abs_self b, abs_nonneg a, hc.2]

/-- **Theorem A for CRRA utility.** If consumption is positive at every bid schedule that could
break even, then for all small `γ ≥ 0` there is exactly one equilibrium. -/
theorem crra_existsUnique [Nonempty ι] (E : Economy ι X S) {κ : ℝ} (hκ : 0 ≤ κ)
    (hpos : ∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) (crra γ) e.1 e.2 := by
  obtain ⟨lo, hi, h0, _, hC⟩ := E.exists_cons_interval hpos
  exact existsUnique_small_risk_aversion E hκ zero_le_one (crra_linearLimit h0) hC

lemma Economy.exists_cons_bound [Nonempty ι] (E : Economy ι X S) :
    ∃ a b, ∀ p ∈ E.priceBox, ∀ x j, E.cons p x j ∈ Set.Icc a b := by
  -- shift income so that consumption is positive, then use the previous lemma
  obtain ⟨l, D, hD, hQ, hb⟩ := E.exists_box
  have := E.nonempty_X
  obtain ⟨x1, h1⟩ := Finite.exists_max fun x : X => |E.y - E.g x - E.b0|
  refine ⟨-(|E.y - E.g x1 - E.b0| + ∑ k, (|l| + |l + D|) * |E.inc k|),
    |E.y - E.g x1 - E.b0| + ∑ k, (|l| + |l + D|) * |E.inc k|, fun p hp x j => ?_⟩
  have hr : |E.revenue p j| ≤ ∑ k, (|l| + |l + D|) * |E.inc k| := by
    unfold Economy.revenue
    rw [sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    split_ifs
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← hb] at hp
      have := hp k (Set.mem_univ k)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le l, abs_nonneg (l + D), this.1]
      · linarith [le_abs_self (l + D), abs_nonneg l, this.2]
    · rw [abs_zero]; positivity
  have h2 := abs_le.1 ((abs_add_le (E.y - E.g x - E.b0) (E.revenue p j)).trans
    (add_le_add (h1 x) hr))
  exact ⟨h2.1, h2.2⟩

/-- **Theorem A for CARA utility.** No condition on consumption is needed. -/
theorem cara_existsUnique [Nonempty ι] (E : Economy ι X S) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) (cara γ) e.1 e.2 := by
  obtain ⟨a, b, hC⟩ := E.exists_cons_bound
  exact existsUnique_small_risk_aversion E hκ zero_le_one (cara_linearLimit a b) hC

/-- Theorem 1 of the paper (linear utility), for logit noise and any slope `m ≥ 0`. -/
theorem linear_existsUnique [Nonempty ι] (E : Economy ι X S) {κ m a : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) (fun c => a + m * c) e.1 e.2 := by
  have h : LinearLimit (fun _ c => a + m * c) m Set.univ := by
    intro η hη
    refine ⟨1, one_pos, fun γ _ _ c _ c' _ => ?_⟩
    simp only [Economy.bend]
    rw [show a + m * c - m * c - (a + m * c' - m * c') = 0 by ring, abs_zero]
    positivity
  obtain ⟨ε, hε, h1⟩ := existsUnique_small_risk_aversion E hκ hm h fun _ _ _ _ => Set.mem_univ _
  exact h1 0 le_rfl hε

end OR01
