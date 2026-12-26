import OR01Three

/-!
# O-R01, noise that is not logit

For exchangeable noise on three debt levels, uniqueness under risk neutrality in all economies is
equivalent to logit choice probabilities. For any other exchangeable noise there is one fixed
economy with at least three equilibria at `γ = 0` and at all small `γ > 0`.
-/

open Finset

namespace OR01

/-- Choice probabilities of additive exchangeable noise on three alternatives: positive,
continuous, unchanged when all values move together, symmetric in the alternatives, and
increasing in the own value. Independent and identically distributed shocks with a continuous
distribution of full support satisfy all of this. -/
structure ExchangeableNoise (P : ChoiceLaw (Fin 3)) : Prop where
  pos : ∀ v j, 0 < P v j
  sum_one : ∀ v, ∑ j, P v j = 1
  cont : ∀ j, Continuous fun v => P v j
  shift : ∀ v c j, P (fun i => v i + c) j = P v j
  exch : ∀ (τ : Equiv.Perm (Fin 3)) v j, P (fun i => v (τ i)) j = P v (τ j)
  mono : ∀ v v' j, v j ≤ v' j → (∀ i, i ≠ j → v i = v' i) → P v j ≤ P v' j

namespace ExchangeableNoise

variable {P : ChoiceLaw (Fin 3)} (hP : ExchangeableNoise P)

include hP

lemma share_shift (v : Fin 3 → ℝ) (c : ℝ) :
    Three.share P (fun i => v i + c) = Three.share P v := by
  unfold Three.share; rw [hP.shift, hP.shift]

/-- If the odds between the two larger debt levels never improve when both become more attractive
relative to the smallest one, the noise is logit. -/
theorem logit_of_antitone
    (h : ∀ D t₁ t₂ : ℝ, t₁ ≤ t₂ → Three.share P ![0, t₂, t₂ + D] ≤ Three.share P ![0, t₁, t₁ + D]) :
    ∃ κ, 0 ≤ κ ∧ P = logit κ := by
  -- exchanging the two larger levels turns the inequality around
  have hswap : ∀ t D, Three.share P ![0, t, t + D] = 1 - Three.share P ![0, t + D, t + D + -D] := by
    intro t D
    have hv : (![0, t + D, t + D + -D] : Fin 3 → ℝ)
        = fun i => (![0, t, t + D] : Fin 3 → ℝ) (Equiv.swap 1 2 i) := by
      funext i; fin_cases i
      · simp [Equiv.swap_apply_of_ne_of_ne]
      · simp
      · simp
    have e1 := hP.exch (Equiv.swap 1 2) ![0, t, t + D] 1
    have e2 := hP.exch (Equiv.swap 1 2) ![0, t, t + D] 2
    rw [← hv] at e1 e2
    rw [Equiv.swap_apply_left] at e1
    rw [Equiv.swap_apply_right] at e2
    unfold Three.share
    rw [e1, e2]
    have h1 := hP.pos ![0, t, t + D] 1; have h2 := hP.pos ![0, t, t + D] 2
    have : P ![0, t, t + D] 1 + P ![0, t, t + D] 2 ≠ 0 := by positivity
    field_simp
    ring
  have hconst : ∀ D t₁ t₂ : ℝ, t₁ ≤ t₂ →
      Three.share P ![0, t₂, t₂ + D] = Three.share P ![0, t₁, t₁ + D] := by
    intro D t₁ t₂ ht
    apply le_antisymm (h D t₁ t₂ ht)
    rw [hswap t₁ D, hswap t₂ D]
    linarith [h (-D) (t₁ + D) (t₂ + D) (by linarith)]
  have hc : ∀ D t : ℝ, Three.share P ![0, t, t + D] = Three.share P ![0, 0, 0 + D] := by
    intro D t
    rcases le_total 0 t with ht | ht
    · exact hconst D 0 t ht
    · exact (hconst D t 0 ht).symm
  -- the odds of 1 against 2 depend on `v 1 - v 2` only
  set F : ℝ → ℝ := fun s => P ![0, 0, 0 + -s] 1 / P ![0, 0, 0 + -s] 2 with hF
  have hodds : ∀ v : Fin 3 → ℝ, P v 1 / P v 2 = F (v 1 - v 2) := by
    intro v
    have hv : v = fun i => (![0, v 1 - v 0, v 1 - v 0 + -(v 1 - v 2)] : Fin 3 → ℝ) i + v 0 := by
      funext i; fin_cases i <;> simp
    have h1 : Three.share P v = Three.share P ![0, 0, 0 + -(v 1 - v 2)] := by
      rw [← hc _ (v 1 - v 0)]
      conv_lhs => rw [hv]
      exact hP.share_shift _ _
    unfold Three.share at h1
    have a1 := hP.pos v 1; have a2 := hP.pos v 2
    have b1 := hP.pos ![0, 0, 0 + -(v 1 - v 2)] 1; have b2 := hP.pos ![0, 0, 0 + -(v 1 - v 2)] 2
    simp only [hF]
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    rw [div_eq_div_iff a2.ne' b2.ne']
    linarith
  have hratio : ∀ (v : Fin 3 → ℝ) i j, P v i / P v j = F (v i - v j) := by
    intro v i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hP.pos v i).ne', sub_self]
      have h1 := hodds (fun _ => 0)
      have h2 := hP.exch (Equiv.swap 1 2) (fun _ => 0) 1
      rw [Equiv.swap_apply_left] at h2
      rw [h2, div_self (hP.pos _ 2).ne', sub_self] at h1
      exact h1
    · obtain ⟨τ, h1, h2⟩ : ∃ τ : Equiv.Perm (Fin 3), τ 1 = i ∧ τ 2 = j := by
        revert i j; decide
      have := hodds (fun a => v (τ a))
      rw [hP.exch, hP.exch, h1, h2] at this
      exact this
  have hFpos : ∀ s, 0 < F s := fun s => div_pos (hP.pos _ _) (hP.pos _ _)
  have hmul : ∀ s t, F (s + t) = F s * F t := by
    intro s t
    have h1 := hratio ![s + t, t, 0] 0 1
    have h2 := hratio ![s + t, t, 0] 1 2
    have h3 := hratio ![s + t, t, 0] 0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
      add_sub_cancel_right] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
    have := (hP.pos ![s + t, t, 0] 1).ne'; have := (hP.pos ![s + t, t, 0] 2).ne'
    field_simp
  have hFc : Continuous F := by
    have hvc : Continuous fun s : ℝ => (![0, 0, 0 + -s] : Fin 3 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.add continuous_neg
    exact ((hP.cont 1).comp hvc).div ((hP.cont 2).comp hvc) fun s => (hP.pos _ _).ne'
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => Real.log (F s)) fun s t => by
    rw [hmul, Real.log_mul (hFpos s).ne' (hFpos t).ne']
  have hgc : Continuous g := hFc.log fun s => (hFpos s).ne'
  have hlin : ∀ t, Real.log (F t) = Real.log (F 1) * t := fun t => by
    have := map_real_smul g hgc t 1
    simp only [smul_eq_mul, mul_one] at this
    rw [mul_comm]; exact this
  have hexp : ∀ t, F t = Real.exp (Real.log (F 1) * t) := fun t => by
    rw [← hlin t, Real.exp_log (hFpos t)]
  refine ⟨Real.log (F 1), ?_, ?_⟩
  · -- own values help, hence the slope is nonnegative
    refine Real.log_nonneg ?_
    have h1 := hratio ![1, 0, 0] 0 1
    have h2 := hratio ![1, 0, 0] 0 2
    have h3 := hP.mono (fun _ => 0) ![1, 0, 0] 0 (by simp) (fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · simp
      · simp)
    have hs := hP.sum_one ![1, 0, 0]
    have hs0 := hP.sum_one (fun _ => 0)
    have k1 := hP.exch (Equiv.swap 0 1) (fun _ => 0) 0
    have k2 := hP.exch (Equiv.swap 0 2) (fun _ => 0) 0
    rw [Equiv.swap_apply_left] at k1 k2
    rw [Fin.sum_univ_three] at hs hs0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at h1 h2
    have p0 := hP.pos ![1, 0, 0] 0; have p1 := hP.pos ![1, 0, 0] 1; have p2 := hP.pos ![1, 0, 0] 2
    rw [div_eq_iff p1.ne'] at h1
    rw [div_eq_iff p2.ne'] at h2
    by_contra hlt
    rw [not_le] at hlt
    have : P ![1, 0, 0] 0 ≥ 1 / 3 := by linarith
    nlinarith
  · funext v a
    unfold logit
    rw [eq_div_iff (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne', mul_sum]
    have : ∀ b ∈ (univ : Finset (Fin 3)), P v a * Real.exp (Real.log (F 1) * v b)
        = P v b * Real.exp (Real.log (F 1) * v a) := by
      intro b _
      have h1 := hratio v a b
      rw [hexp, div_eq_iff (hP.pos v b).ne', mul_sub, Real.exp_sub] at h1
      rw [h1]
      have := (Real.exp_pos (Real.log (F 1) * v b)).ne'
      field_simp
    rw [sum_congr rfl this, ← sum_mul, hP.sum_one, one_mul]

/-- If the odds between the two larger debt levels improve somewhere, there is a risk-neutral
economy whose share map crosses the diagonal from below. -/
lemma exists_crossing {D t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hr : Three.share P ![0, t₁, t₁ + D] < Three.share P ![0, t₂, t₂ + D])
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ T : Three, T.β = β ∧ T.δ = δ ∧ T.y = 1 ∧ T.q = ![3, 2, 1] ∧ T.w 1 < T.w 0 ∧ T.w 2 < T.w 1 ∧
      ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ Three.share P (T.values (fun c => c) a) < a ∧
        b < Three.share P (T.values (fun c => c) b) := by
  set r₁ := Three.share P ![0, t₁, t₁ + D] with hr1
  set r₂ := Three.share P ![0, t₂, t₂ + D] with hr2
  have h1 := Three.share_mem hP.pos ![0, t₁, t₁ + D]
  have h2 := Three.share_mem hP.pos ![0, t₂, t₂ + D]
  rw [← hr1] at h1; rw [← hr2] at h2
  set n1 := 2 * (t₂ - t₁) / (r₂ - r₁) + |t₁| + 1 with hn1
  have hg : 0 < r₂ - r₁ := sub_pos.2 hr
  have hd : 0 < t₂ - t₁ := sub_pos.2 ht
  have h3 : 0 < 2 * (t₂ - t₁) / (r₂ - r₁) := by positivity
  have hn1p : 0 < n1 := by have := abs_nonneg t₁; positivity
  set a := r₁ + (r₂ - r₁) / 4 with ha
  set b := a + (t₂ - t₁) / n1 with hb
  have hstep : (t₂ - t₁) / n1 < (r₂ - r₁) / 2 := by
    rw [div_lt_iff₀ hn1p]
    have : (r₂ - r₁) / 2 * n1 = (t₂ - t₁) + (r₂ - r₁) / 2 * (|t₁| + 1) := by
      rw [hn1]; field_simp; ring
    rw [this]
    have := abs_nonneg t₁
    have : 0 < (r₂ - r₁) / 2 * (|t₁| + 1) := by positivity
    linarith
  have hpos : 0 < (t₂ - t₁) / n1 := by positivity
  let T : Three :=
    { n1 := n1, n2 := |D| + 1, hn1 := hn1p, hn2 := by positivity, y := 1
      w := ![0, t₁ - (1 + a) * n1, t₁ - (1 + a) * n1 + (D - (|D| + 1))]
      q := ![3, 2, 1], β := β, hβ := hβ, δ := δ, hδ := hδ }
  have hval : ∀ ρ, T.values (fun c => c) ρ
      = fun i => (![0, t₁ + (ρ - a) * n1, t₁ + (ρ - a) * n1 + D] : Fin 3 → ℝ) i + 1 := by
    intro ρ
    funext i
    fin_cases i
    · simp [Three.values, T]
    · simp [Three.values, T]; ring
    · simp [Three.values, T]; ring
  refine ⟨T, rfl, rfl, rfl, rfl, ?_, ?_, a, b, by linarith, by linarith, by linarith, ?_, ?_⟩
  · simp only [T, Matrix.cons_val_one, Matrix.cons_val_zero]
    have : t₁ < n1 := by have := le_abs_self t₁; linarith
    have : 0 < a * n1 := mul_pos (by linarith) hn1p
    linarith
  · simp only [T, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    linarith [le_abs_self D]
  · rw [hval, hP.share_shift, sub_self, zero_mul, add_zero, ← hr1]; linarith
  · have e : t₁ + (b - a) * n1 = t₂ := by
      rw [hb, add_sub_cancel_left, div_mul_cancel₀ _ hn1p.ne']; ring
    rw [hval, hP.share_shift, e, ← hr2]; linarith

/-- The crossing survives small changes of the utility function. -/
lemma three_of_family {T : Three} (hy : T.y = 1) (hq : T.q = ![3, 2, 1]) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h1 : Three.share P (T.values (fun c => c) a) < a)
    (h2 : b < Three.share P (T.values (fun c => c) b)) {U : ℝ → ℝ → ℝ}
    (hU : LinearLimit U 1 (Set.Icc 1 (1 + (2 * T.n1 + T.n2)))) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ThreeEquilibria T.eco P (U γ) := by
  have hsc := Three.continuous_share hP.pos hP.cont
  have hn1 := T.hn1; have hn2 := T.hn2
  set M := 2 * T.n1 + T.n2 with hM
  have hMp : 0 < M := by positivity
  obtain ⟨τ₁, hτ₁, k₁⟩ := Metric.eventually_nhds_iff.1
    (hsc.continuousAt.eventually_lt continuousAt_const h1)
  obtain ⟨τ₂, hτ₂, k₂⟩ := Metric.eventually_nhds_iff.1
    (continuousAt_const.eventually_lt hsc.continuousAt h2)
  set τ := min τ₁ τ₂ with hτ
  have hτp : 0 < τ := lt_min hτ₁ hτ₂
  obtain ⟨ε, hε, h⟩ := hU (τ / (2 * M)) (by positivity)
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hN := h γ g0 g1
  -- the three consumption levels
  have hcons : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (1 + (1 + ρ) * T.n1) ∈ Set.Icc 1 (1 + M) ∧
      (1 + ((1 + ρ) * T.n1 + T.n2)) ∈ Set.Icc 1 (1 + M) := by
    rintro ρ ⟨r0, r1⟩
    have := mul_nonneg r0 hn1.le
    have := mul_nonneg (sub_nonneg.2 r1) hn1.le
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have h1mem : (1 : ℝ) ∈ Set.Icc 1 (1 + M) := ⟨le_rfl, by linarith⟩
  have hvU : ∀ ρ, T.values (U γ) ρ = ![U γ 1 + T.w 0, U γ (1 + (1 + ρ) * T.n1) + T.w 1,
      U γ (1 + ((1 + ρ) * T.n1 + T.n2)) + T.w 2] := by
    intro ρ
    unfold Three.values
    rw [hy, hq]
    norm_num
  have hvI : ∀ ρ, T.values (fun c => c) ρ = ![1 + T.w 0, (1 + (1 + ρ) * T.n1) + T.w 1,
      (1 + ((1 + ρ) * T.n1 + T.n2)) + T.w 2] := by
    intro ρ
    unfold Three.values
    rw [hy, hq]
    norm_num
  -- values under `U γ`, shifted, are close to the linear ones
  have hclose : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      dist (fun i => T.values (U γ) ρ i + (1 - U γ 1)) (T.values (fun c => c) ρ) < τ := by
    intro ρ hρ
    obtain ⟨m1, m2⟩ := hcons ρ hρ
    have hb1 := hN _ m1 _ h1mem
    have hb2 := hN _ m2 _ h1mem
    have hs : τ / (2 * M) * M = τ / 2 := by field_simp
    have hle : ∀ c ∈ Set.Icc (1 : ℝ) (1 + M), τ / (2 * M) * |c - 1| ≤ τ / 2 := by
      rintro c ⟨c1, c2⟩
      rw [← hs, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [dist_pi_lt_iff hτp]
    intro i
    rw [hvU, hvI, Real.dist_eq]
    unfold Economy.bend at hb1 hb2
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show U γ 1 + T.w 0 + (1 - U γ 1) - (1 + T.w 0) = 0 by ring, abs_zero]; exact hτp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine lt_of_le_of_lt ?_ (half_lt_self hτp)
      refine le_trans (le_of_eq ?_) (hb1.trans (hle _ m1))
      congr 1; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      refine lt_of_le_of_lt ?_ (half_lt_self hτp)
      refine le_trans (le_of_eq ?_) (hb2.trans (hle _ m2))
      congr 1; ring
  have c1 : Three.share P (T.values (U γ) a) < a := by
    rw [← hP.share_shift _ (1 - U γ 1)]
    exact k₁ ((hclose a ⟨ha.le, by linarith⟩).trans_le (min_le_left _ _))
  have c2 : b < Three.share P (T.values (U γ) b) := by
    rw [← hP.share_shift _ (1 - U γ 1)]
    exact k₂ ((hclose b ⟨by linarith, hb.le⟩).trans_le (min_le_right _ _))
  have hUc : ContinuousOn (U γ) (Set.Icc 1 (1 + M)) := hN.continuousOn (by positivity)
  have hcont : ContinuousOn (fun ρ => Three.share P (T.values (U γ) ρ)) (Set.Icc 0 1) := by
    refine hsc.comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => ?_
    simp only [hvU]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact continuousOn_const
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ContinuousOn.add (hUc.comp ?_ fun ρ hρ => (hcons ρ hρ).1) continuousOn_const
      fun_prop
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      refine ContinuousOn.add (hUc.comp ?_ fun ρ hρ => (hcons ρ hρ).2) continuousOn_const
      fun_prop
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, d₁, d₂, d₃⟩ :=
    T.three_equilibria hP.pos (by rw [hq]; simp) hcont ha hab hb c1 c2
  exact ⟨e₁, e₂, e₃, he₁, he₂, he₃, fun h => d₁ (by rw [h]), fun h => d₂ (by rw [h]),
    fun h => d₃ (by rw [h])⟩

/-- **Non-logit noise breaks the conjecture.** If exchangeable noise is not logit, there is one
economy with decreasing continuation values, positive bond values and positive consumption at
every bid schedule that could break even, which has at least three equilibria for every CRRA
coefficient and every CARA coefficient in `[0, ε)`, risk neutrality included. -/
theorem multiplicity (hne : ¬ ∃ κ, 0 ≤ κ ∧ P = logit κ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ E : Economy (Fin 3) Unit Unit, E.β = β ∧ E.δ = δ ∧ StrictAnti E.EV ∧ StrictAnti E.EQ ∧
      (∀ j, 0 < E.EQ j) ∧ (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ThreeEquilibria E P (crra γ) ∧ ThreeEquilibria E P (cara γ) := by
  have : ∃ D t₁ t₂ : ℝ, t₁ ≤ t₂ ∧
      Three.share P ![0, t₁, t₁ + D] < Three.share P ![0, t₂, t₂ + D] := by
    by_contra hcon
    push Not at hcon
    exact hne (hP.logit_of_antitone hcon)
  obtain ⟨D, t₁, t₂, ht, hr⟩ := this
  have ht' : t₁ < t₂ := lt_of_le_of_ne ht fun h => by rw [h] at hr; exact lt_irrefl _ hr
  obtain ⟨T, rfl, rfl, hy, hq, hw1, hw2, a, b, ha, hab, hb, h1, h2⟩ :=
    hP.exists_crossing ht' hr hβ hδ
  have hn1 := T.hn1; have hn2 := T.hn2
  obtain ⟨ε₁, hε₁, k₁⟩ := hP.three_of_family hy hq ha hab hb h1 h2 (U := crra)
    (crra_linearLimit one_pos)
  obtain ⟨ε₂, hε₂, k₂⟩ := hP.three_of_family hy hq ha hab hb h1 h2 (U := cara)
    (cara_linearLimit _ _)
  have hEV : ∀ j, T.eco.EV j = T.w j / T.β := fun j => by
    rw [eq_div_iff T.hβ.ne', mul_comm]; exact T.βEV j
  have hEQ : ∀ j, T.eco.EQ j = T.q j / T.δ := fun j => by
    rw [eq_div_iff T.hδ.ne', mul_comm]; exact T.δEQ j
  have hq0 : ∀ j, 1 ≤ T.q j := fun j => by rw [hq]; fin_cases j <;> simp
  refine ⟨T.eco, rfl, rfl, ?_, ?_, ?_, ?_, min ε₁ ε₂, lt_min hε₁ hε₂, fun γ g0 g1 =>
    ⟨k₁ γ g0 (g1.trans_le (min_le_left _ _)), k₂ γ g0 (g1.trans_le (min_le_right _ _))⟩⟩
  · refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    rw [hEV, hEV]
    refine div_lt_div_of_pos_right ?_ T.hβ
    fin_cases i
    · exact hw1
    · exact hw2
  · refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    rw [hEQ, hEQ]
    refine div_lt_div_of_pos_right ?_ T.hδ
    rw [hq]
    fin_cases i <;> norm_num
  · intro j; rw [hEQ]; exact div_pos (by linarith [hq0 j]) T.hδ
  · intro p hp x j
    have hp1 : ∀ k, 0 < p k := fun k => by
      obtain ⟨⟨i, hi⟩, _⟩ := hp k
      rw [T.δEQ] at hi
      linarith [hq0 i]
    have a1 := mul_pos (hp1 1) hn1; have a2 := mul_pos (hp1 2) hn2
    rw [T.cons_eq, hy]
    fin_cases j
    · simp
    · simp; linarith
    · simp; linarith

/-- **Characterisation.** For exchangeable noise on three debt levels, risk neutrality gives at
most one equilibrium in every economy with decreasing continuation values if and only if the noise
is logit. -/
theorem riskNeutral_unique_iff_logit :
    (∀ E : Economy (Fin 3) Unit Unit, StrictAnti E.EV → StrictAnti E.EQ →
      ∀ e e' : (Fin 3 → ℝ) × (Unit → Fin 3 → ℝ),
        IsEquilibrium E P (fun c => c) e.1 e.2 → IsEquilibrium E P (fun c => c) e'.1 e'.2 → e = e')
      ↔ ∃ κ, 0 ≤ κ ∧ P = logit κ := by
  constructor
  · intro h
    by_contra hne
    have : ∃ D t₁ t₂ : ℝ, t₁ ≤ t₂ ∧
        Three.share P ![0, t₁, t₁ + D] < Three.share P ![0, t₂, t₂ + D] := by
      by_contra hcon
      push Not at hcon
      exact hne (hP.logit_of_antitone hcon)
    obtain ⟨E, -, -, hV, hQ, -, -, ε, hε, h3⟩ := hP.multiplicity hne one_pos one_pos
    obtain ⟨e₁, e₂, e₃, he₁, he₂, -, d₁, -, -⟩ := (h3 0 le_rfl hε).2
    have hc : cara 0 = fun c => c := by funext c; exact cara_zero c
    rw [hc] at he₁ he₂
    exact d₁ (by rw [h E hV hQ e₁ e₂ he₁ he₂])
  · rintro ⟨κ, hκ, rfl⟩ E _ _ e e' he he'
    have h := linear_existsUnique E (m := 1) (a := 0) hκ zero_le_one
    simp only [zero_add, one_mul] at h
    exact h.unique he he'

end ExchangeableNoise

end OR01
