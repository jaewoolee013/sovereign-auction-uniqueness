import OR01Ratio

/-!
# O-R01, one auction with two debt levels: the sharp threshold

Debt levels `n0 < n0 + n1`, one period debt, both levels are issuance. The bid for the first
block `n0` is executed at either level, the bid for the second block only at the high level.
-/

open Finset

namespace OR01

/-- Data of a two-point auction; `ω` is the discounted gain in continuation value from the low to
the high debt level (negative in applications). -/
structure Two where
  n0 : ℝ
  n1 : ℝ
  hn0 : 0 < n0
  hn1 : 0 < n1
  /-- debt service due today (one period debt) -/
  due : ℝ
  /-- income net of spending and debt service -/
  y : ℝ
  ω : ℝ
  q0 : ℝ
  q1 : ℝ
  β : ℝ
  hβ : 0 < β
  δ : ℝ
  hδ : 0 < δ

namespace Two

variable (T : Two)

noncomputable def eco : Economy (Fin 2) Unit Unit where
  debt := ![T.n0, T.n0 + T.n1]
  debt_mono := by
    have h1 := T.hn1
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i; simp [h1]
  b0 := T.due
  lam := 1
  y := T.y + T.due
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
  V := fun _ => ![0, T.ω / T.β]
  Q := fun _ => ![T.q0 / T.δ, T.q1 / T.δ]

lemma resid : T.eco.resid = 0 := by simp [Economy.resid, eco]

lemma βEV0 : T.eco.β * T.eco.EV 0 = 0 := by simp [Economy.EV, eco]

lemma βEV1 : T.eco.β * T.eco.EV 1 = T.ω := by
  simp only [Economy.EV, eco, univ_unique, sum_const, card_singleton, one_smul, one_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [T.hβ.ne']

lemma δEQ0 : T.eco.δ * T.eco.EQ 0 = T.q0 := by
  simp only [Economy.EQ, eco, univ_unique, sum_const, card_singleton, one_smul, one_mul,
    Matrix.cons_val_zero]
  field_simp [T.hδ.ne']

lemma δEQ1 : T.eco.δ * T.eco.EQ 1 = T.q1 := by
  simp only [Economy.EQ, eco, univ_unique, sum_const, card_singleton, one_smul, one_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [T.hδ.ne']

lemma issue (j : Fin 2) : T.eco.resid ≤ T.eco.debt j := by
  rw [resid]
  have h0 := T.hn0; have h1 := T.hn1
  fin_cases j
  · simp [eco, h0.le]
  · simp [eco]; positivity

lemma accept0 : T.eco.accept 0 = {0, 1} := by
  unfold Economy.accept; rw [ite_eq_left (T.issue 0)]; decide

lemma accept1 : T.eco.accept 1 = {1} := by
  unfold Economy.accept; rw [ite_eq_left (T.issue 1)]; decide

lemma inc0 : T.eco.inc 0 = T.n0 := by
  unfold Economy.inc
  rw [ite_eq_left (T.issue 0), show univ.filter (fun j : Fin 2 => j < 0) = ∅ by decide, fold_empty,
    resid]
  simp [eco]

lemma inc1 : T.eco.inc 1 = T.n1 := by
  have h0 := T.hn0
  unfold Economy.inc
  rw [ite_eq_left (T.issue 1), show univ.filter (fun j : Fin 2 => j < 1) = {0} by decide,
    fold_singleton, resid]
  simp [eco, h0.le]

lemma cons0 (p : Fin 2 → ℝ) (x : Unit) : T.eco.cons p x 0 = T.y + p 0 * T.n0 := by
  have : T.eco.y - T.eco.g x - T.eco.b0 = T.y := by simp only [eco]; ring
  unfold Economy.cons Economy.revenue
  rw [this, sum_filter, Fin.sum_univ_two, accept0, accept1, inc0]
  simp

lemma cons1 (p : Fin 2 → ℝ) (x : Unit) :
    T.eco.cons p x 1 = T.y + p 0 * T.n0 + p 1 * T.n1 := by
  have : T.eco.y - T.eco.g x - T.eco.b0 = T.y := by simp only [eco]; ring
  unfold Economy.cons Economy.revenue
  rw [this, sum_filter, Fin.sum_univ_two, accept0, accept1, inc0, inc1]
  simp; ring

/-- Consumption at the low debt level when the first block trades at `q1 + (q0 - q1) s`. -/
def low (s : ℝ) : ℝ := T.y + (T.q1 + (T.q0 - T.q1) * s) * T.n0

/-- Utility gain from staying at the low level, when that level has probability `s`. -/
def gain (u : ℝ → ℝ) (s : ℝ) : ℝ := u (T.low s) - u (T.low s + T.q1 * T.n1) - T.ω

/-- Equilibria are the solutions `s ∈ (0, 1)` of `s = 1 / (1 + exp (-κ gain s))`; here one
direction. -/
lemma equilibrium_of_root {κ : ℝ} {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (h : κ * T.gain u s = Real.log (s / (1 - s))) :
    ∃ e : (Fin 2 → ℝ) × (Unit → Fin 2 → ℝ), IsEquilibrium T.eco (logit κ) u e.1 e.2 ∧
      e.1 0 = T.q1 + (T.q0 - T.q1) * s := by
  set p : Fin 2 → ℝ := ![T.q1 + (T.q0 - T.q1) * s, T.q1] with hp
  have v0 : ∀ x, T.eco.val u p x 0 = u (T.low s) := fun x => by
    unfold Economy.val; rw [T.βEV0, T.cons0]; simp [hp, low]
  have v1 : ∀ x, T.eco.val u p x 1 = u (T.low s + T.q1 * T.n1) + T.ω := fun x => by
    unfold Economy.val; rw [T.βEV1, T.cons1]; simp [hp, low]
  have hs' : 0 < 1 - s := by linarith
  have hexp : Real.exp (κ * u (T.low s)) * (1 - s)
      = s * Real.exp (κ * (u (T.low s + T.q1 * T.n1) + T.ω)) := by
    have h2 := congrArg Real.exp h
    rw [Real.exp_log (by positivity)] at h2
    have h3 : κ * u (T.low s) = κ * T.gain u s + κ * (u (T.low s + T.q1 * T.n1) + T.ω) := by
      unfold gain; ring
    rw [h3, Real.exp_add, h2]
    field_simp
  refine ⟨(p, fun x => logit κ (T.eco.val u p x)), ⟨fun _ _ => rfl, fun k => ?_⟩, by simp [hp]⟩
  have hμ : ∀ x, T.eco.μ x = 1 := fun _ => rfl
  simp only [univ_unique, sum_singleton, hμ, one_mul]
  have hZ : 0 < Real.exp (κ * u (T.low s)) + Real.exp (κ * (u (T.low s + T.q1 * T.n1) + T.ω)) := by
    positivity
  fin_cases k
  · simp only [Fin.zero_eta, accept0]
    rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton,
      mul_add T.eco.δ, mul_left_comm T.eco.δ, mul_left_comm T.eco.δ, T.δEQ0, T.δEQ1]
    unfold logit
    simp only [Fin.sum_univ_two, v0, v1]
    simp only [hp, Matrix.cons_val_zero]
    field_simp
    linear_combination (T.q0 - T.q1) * (-hexp)
  · simp only [Fin.mk_one, accept1, sum_singleton]
    rw [mul_left_comm T.eco.δ, T.δEQ1]
    simp only [hp, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- Conversely every equilibrium comes from a root. -/
lemma root_of_equilibrium {κ : ℝ} {u : ℝ → ℝ} {p : Fin 2 → ℝ} {π : Unit → Fin 2 → ℝ}
    (h : IsEquilibrium T.eco (logit κ) u p π) :
    ∃ s, 0 < s ∧ s < 1 ∧ κ * T.gain u s = Real.log (s / (1 - s)) ∧
      p = ![T.q1 + (T.q0 - T.q1) * s, T.q1] := by
  have hμ : ∀ x, T.eco.μ x = 1 := fun _ => rfl
  set v := T.eco.val u p () with hv
  have hπ : ∀ j, π () j = logit κ v j := fun j => h.policy () j
  have h0 := logit_pos κ v 0
  have h1 := logit_pos κ v 1
  have hsum := logit_sum κ v
  rw [Fin.sum_univ_two] at hsum
  have e1 := h.zero_profit 1
  have e0 := h.zero_profit 0
  simp only [univ_unique, sum_singleton, hμ, one_mul, accept1, accept0] at e0 e1
  rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton,
      mul_add T.eco.δ, mul_left_comm T.eco.δ, mul_left_comm T.eco.δ, T.δEQ0, T.δEQ1] at e0
  rw [mul_left_comm T.eco.δ, T.δEQ1] at e1
  change p 1 * π () 1 = π () 1 * T.q1 at e1
  change p 0 * (π () 0 + π () 1) = π () 0 * T.q0 + π () 1 * T.q1 at e0
  rw [hπ, hπ] at e0
  rw [hπ] at e1
  have p1 : p 1 = T.q1 := mul_right_cancel₀ h1.ne' (by rw [e1]; ring)
  obtain ⟨s, hs⟩ : ∃ s, s = logit κ v 0 := ⟨_, rfl⟩
  rw [← hs] at hsum e0 h0
  have hs1 : logit κ v 1 = 1 - s := by linarith
  have p0 : p 0 = T.q1 + (T.q0 - T.q1) * s := by
    rw [hsum, mul_one] at e0; rw [e0, hs1]; ring
  have v0 : v 0 = u (T.low s) := by
    rw [hv]; unfold Economy.val; rw [T.βEV0, T.cons0, p0]; simp [low]
  have v1 : v 1 = u (T.low s + T.q1 * T.n1) + T.ω := by
    rw [hv]; unfold Economy.val; rw [T.βEV1, T.cons1, p0, p1]; simp [low]
  refine ⟨s, h0, by linarith, ?_, ?_⟩
  · have hodds : logit κ v 0 / logit κ v 1 = Real.exp (κ * (v 0 - v 1)) := by
      unfold logit
      rw [div_div_div_cancel_right₀ (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne',
        ← Real.exp_sub, mul_sub]
    have hr : s / (1 - s) = Real.exp (κ * T.gain u s) := by
      rw [← hs, hs1, v0, v1] at hodds
      rw [hodds]
      congr 2
      unfold gain; ring
    rw [hr, Real.log_exp]
  · funext j
    fin_cases j
    · simpa using p0
    · simpa using p1

/-- The same auction with another gain in continuation value. -/
def withω (ω : ℝ) : Two := { T with ω := ω }

lemma low_withω (ω s : ℝ) : (T.withω ω).low s = T.low s := rfl

lemma gain_withω (u : ℝ → ℝ) (ω s : ℝ) :
    (T.withω ω).gain u s = u (T.low s) - u (T.low s + T.q1 * T.n1) - ω := rfl

/-- Strength of the self-fulfilling feedback at `s`: lost curvature times value at stake. -/
def feedback (u' : ℝ → ℝ) (s : ℝ) : ℝ :=
  (u' (T.low s) - u' (T.low s + T.q1 * T.n1)) * ((T.q0 - T.q1) * T.n0)

lemma hasDerivAt_excess {κ : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' (T.low s)) (T.low s) ∧
      HasDerivAt u (u' (T.low s + T.q1 * T.n1)) (T.low s + T.q1 * T.n1)) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => κ * T.gain u s - Real.log (s / (1 - s)))
      (κ * T.feedback u' s - 1 / (s * (1 - s))) s := by
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hfb : κ * T.feedback u' s = κ * (u' (T.low s) * ((T.q0 - T.q1) * T.n0)
      - u' (T.low s + T.q1 * T.n1) * ((T.q0 - T.q1) * T.n0)) := by unfold feedback; ring
  rw [hfb]
  have hlow : HasDerivAt T.low ((T.q0 - T.q1) * T.n0) s := by
    have h := ((((hasDerivAt_id' s).const_mul (T.q0 - T.q1)).const_add T.q1).mul_const T.n0).const_add
      T.y
    rw [mul_one] at h; exact h
  have h1 : HasDerivAt (fun s => u (T.low s)) _ s := (hu s hs).1.comp s hlow
  have h2 : HasDerivAt (fun s => u (T.low s + T.q1 * T.n1)) _ s :=
    HasDerivAt.comp s (h := fun s => T.low s + T.q1 * T.n1) (hu s hs).2
      (hlow.add_const (T.q1 * T.n1))
  have h3 : HasDerivAt (fun s => κ * T.gain u s) _ s :=
    ((h1.fun_sub h2).sub_const T.ω).const_mul κ
  have h4 : HasDerivAt (fun s : ℝ => Real.log (s / (1 - s))) (1 / (s * (1 - s))) s := by
    have h5 := (hasDerivAt_id' s).fun_div ((hasDerivAt_id' s).const_sub 1) hs1.ne'
    have h6 := h5.log (div_pos hs.1 hs1).ne'
    convert h6 using 1
    have := hs.1.ne'
    field_simp
    ring
  exact h3.fun_sub h4

/-- Log odds are arbitrarily negative near zero. -/
lemma exists_low_odds (M : ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ t, 0 < t ∧ t < a ∧ Real.log (t / (1 - t)) < -M := by
  refine ⟨min (a / 2) (Real.exp (-M) / 4), by positivity, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · set t := min (a / 2) (Real.exp (-M) / 4) with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ a / 2 := min_le_left _ _
    have t2 : t ≤ Real.exp (-M) / 4 := min_le_right _ _
    have hs : 0 < 1 - t := by linarith
    rw [← Real.log_exp (-M)]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_iff₀ hs]
    nlinarith [Real.exp_pos (-M)]

/-- **At most one equilibrium below the sharp threshold.** -/
theorem unique_of_feedback_lt {κ : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' (T.low s)) (T.low s) ∧
      HasDerivAt u (u' (T.low s + T.q1 * T.n1)) (T.low s + T.q1 * T.n1))
    (h : ∀ s ∈ Set.Ioo (0 : ℝ) 1, κ * T.feedback u' s * (s * (1 - s)) < 1)
    (e e' : (Fin 2 → ℝ) × (Unit → Fin 2 → ℝ)) (he : IsEquilibrium T.eco (logit κ) u e.1 e.2)
    (he' : IsEquilibrium T.eco (logit κ) u e'.1 e'.2) : e = e' := by
  obtain ⟨s, s0, s1, hs, hp⟩ := T.root_of_equilibrium he
  obtain ⟨t, t0, t1, ht, hq⟩ := T.root_of_equilibrium he'
  have hanti : StrictAntiOn (fun s => κ * T.gain u s - Real.log (s / (1 - s)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (fun r hr =>
      (T.hasDerivAt_excess hu hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(T.hasDerivAt_excess hu hr).deriv, sub_neg, lt_div_iff₀ (mul_pos hr.1 (sub_pos.2 hr.2))]
    exact h r hr
  have hst : s = t := hanti.injOn ⟨s0, s1⟩ ⟨t0, t1⟩ (by simp only [hs, ht, sub_self])
  have hpq : e.1 = e'.1 := by rw [hp, hq, hst]
  refine Prod.ext hpq ?_
  funext x j
  rw [he.policy, he'.policy, hpq]

/-- **Three equilibria above the sharp threshold**, for a suitable continuation value. -/
theorem three_of_feedback_gt {κ : ℝ} {u u' : ℝ → ℝ} (hq : T.q1 ≠ T.q0)
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' (T.low s)) (T.low s) ∧
      HasDerivAt u (u' (T.low s + T.q1 * T.n1)) (T.low s + T.q1 * T.n1))
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (h : 1 < κ * T.feedback u' c * (c * (1 - c))) :
    ∃ ω, ThreeEquilibria (T.withω ω).eco (logit κ) u := by
  have hκ : κ ≠ 0 := by rintro rfl; norm_num at h
  -- choose the continuation value that makes `c` an equilibrium
  set ω := u (T.low c) - u (T.low c + T.q1 * T.n1) - Real.log (c / (1 - c)) / κ with hω
  set T' := T.withω ω with hT'
  refine ⟨ω, ?_⟩
  set H : ℝ → ℝ := fun s => κ * T'.gain u s - Real.log (s / (1 - s)) with hH
  have hu' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' (T'.low s)) (T'.low s) ∧
      HasDerivAt u (u' (T'.low s + T'.q1 * T'.n1)) (T'.low s + T'.q1 * T'.n1) := fun s hs =>
    hu s (Set.Ioo_subset_Icc_self hs)
  have hHc : H c = 0 := by
    simp only [hH, hT', T.gain_withω, hω]
    field_simp
    ring
  have hder := T'.hasDerivAt_excess (κ := κ) hu' hc
  have hpos : 0 < κ * T'.feedback u' c - 1 / (c * (1 - c)) := by
    rw [sub_pos, div_lt_iff₀ (mul_pos hc.1 (sub_pos.2 hc.2))]; exact h
  have hcont : ContinuousOn H (Set.Ioo (0 : ℝ) 1) := fun r hr =>
    (T'.hasDerivAt_excess hu' hr).continuousAt.continuousWithinAt
  -- `H` is negative just below `c` and positive just above
  have hslope : ∀ᶠ r in nhdsWithin c {c}ᶜ, 0 < slope H c r :=
    (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hpos)
  have hsl : ∀ r, slope H c r = H r / (r - c) := fun r => by
    rw [slope_def_field, hHc, sub_zero]
  obtain ⟨a, ha0, hac, haH⟩ : ∃ a, 0 < a ∧ a < c ∧ H a < 0 := by
    have h1 : ∀ᶠ r in nhdsWithin c (Set.Iio c), 0 < slope H c r :=
      hslope.filter_mono (nhdsWithin_mono c fun r hr => ne_of_lt hr)
    have h2 : ∀ᶠ r in nhdsWithin c (Set.Iio c), r ∈ Set.Ioo 0 c := Ioo_mem_nhdsLT hc.1
    obtain ⟨r, r1, r2⟩ := (h1.and h2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) (by linarith [r2.2])))
  obtain ⟨b, hcb, hb1, hbH⟩ : ∃ b, c < b ∧ b < 1 ∧ 0 < H b := by
    have h1 : ∀ᶠ r in nhdsWithin c (Set.Ioi c), 0 < slope H c r :=
      hslope.filter_mono (nhdsWithin_mono c fun r hr => ne_of_gt hr)
    have h2 : ∀ᶠ r in nhdsWithin c (Set.Ioi c), r ∈ Set.Ioo c 1 := Ioo_mem_nhdsGT hc.2
    obtain ⟨r, r1, r2⟩ := (h1.and h2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (by linarith [r2.1])))
  -- the gain is bounded, so the log odds dominate at both ends
  have hgc : ContinuousOn (fun s => κ * T'.gain u s) (Set.Icc 0 1) := by
    have hl : Continuous T.low := by unfold low; fun_prop
    have c1 : ContinuousOn (fun s => u (T.low s)) (Set.Icc 0 1) := fun r hr =>
      (ContinuousAt.comp (f := T.low) (hu r hr).1.continuousAt hl.continuousAt).continuousWithinAt
    have c2 : ContinuousOn (fun s => u (T.low s + T.q1 * T.n1)) (Set.Icc 0 1) := fun r hr =>
      (ContinuousAt.comp (f := fun s => T.low s + T.q1 * T.n1) (hu r hr).2.continuousAt
        (hl.add continuous_const).continuousAt).continuousWithinAt
    exact continuousOn_const.mul ((c1.sub c2).sub continuousOn_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  obtain ⟨t, t0, ta, tM⟩ := exists_low_odds M ha0 (hac.trans hc.2)
  obtain ⟨r, r0, rb, rM⟩ := exists_low_odds M (sub_pos.2 hb1) (by linarith [hc.1])
  have hHt : 0 < H t := by
    have := (abs_le.1 (hM t ⟨t0.le, by linarith [hc.2]⟩)).1
    simp only [hH]; linarith
  have hHr : H (1 - r) < 0 := by
    have h1 := (abs_le.1 (hM (1 - r) ⟨by linarith [hc.1], by linarith⟩)).2
    have h2 : Real.log ((1 - r) / (1 - (1 - r))) = -Real.log (r / (1 - r)) := by
      rw [← Real.log_inv, inv_div, sub_sub_cancel]
    simp only [hH]; rw [h2]; linarith
  obtain ⟨x, ⟨x1, x2⟩, x3⟩ := intermediate_value_Ioo' ta.le
    (hcont.mono fun z hz => ⟨t0.trans_le hz.1, by linarith [hz.2, hc.2]⟩) ⟨haH, hHt⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Ioo' (show b ≤ 1 - r by linarith)
    (hcont.mono fun z hz => ⟨by linarith [hz.1, hc.1], by linarith [hz.2]⟩) ⟨hHr, hbH⟩
  obtain ⟨e₁, he₁, k₁⟩ := T'.equilibrium_of_root (by linarith) (by linarith [hc.2])
    (sub_eq_zero.1 x3)
  obtain ⟨e₂, he₂, k₂⟩ := T'.equilibrium_of_root hc.1 hc.2 (sub_eq_zero.1 hHc)
  obtain ⟨e₃, he₃, k₃⟩ := T'.equilibrium_of_root (by linarith [hc.1]) (by linarith)
    (sub_eq_zero.1 z3)
  have hne : T.q0 - T.q1 ≠ 0 := sub_ne_zero.2 hq.symm
  refine ⟨e₁, e₂, e₃, he₁, he₂, he₃, ?_, ?_, ?_⟩
  · intro h; have h := congrFun h 0; rw [k₁, k₂] at h
    have := mul_left_cancel₀ hne (add_left_cancel h); linarith
  · intro h; have h := congrFun h 0; rw [k₂, k₃] at h
    have := mul_left_cancel₀ hne (add_left_cancel h); linarith
  · intro h; have h := congrFun h 0; rw [k₁, k₃] at h
    have := mul_left_cancel₀ hne (add_left_cancel h); linarith

/-- Two-point auctions always have an equilibrium when utility is continuous. -/
theorem exists_equilibrium {κ : ℝ} {u : ℝ → ℝ}
    (hc : ContinuousOn (fun s => κ * T.gain u s) (Set.Icc 0 1)) :
    ∃ e : (Fin 2 → ℝ) × (Unit → Fin 2 → ℝ), IsEquilibrium T.eco (logit κ) u e.1 e.2 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨t, t0, ta, tM⟩ := exists_low_odds M (a := 1 / 2) (by norm_num) (by norm_num)
  have h1 := (abs_le.1 (hM t ⟨t0.le, by linarith⟩)).1
  have h2 := (abs_le.1 (hM (1 - t) ⟨by linarith, by linarith⟩)).2
  have h3 : Real.log ((1 - t) / (1 - (1 - t))) = -Real.log (t / (1 - t)) := by
    rw [← Real.log_inv, inv_div, sub_sub_cancel]
  have hcont : ContinuousOn (fun s => κ * T.gain u s - Real.log (s / (1 - s)))
      (Set.Icc t (1 - t)) := by
    refine (hc.mono (Set.Icc_subset_Icc t0.le (by linarith))).sub fun s hs => ?_
    have s0 : 0 < s := t0.trans_le hs.1
    have s1 : 0 < 1 - s := by linarith [hs.2]
    exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) s1.ne').log
      (div_pos s0 s1).ne').continuousWithinAt
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (show t ≤ 1 - t by linarith) hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simp only [h3]; linarith, by linarith⟩)
  obtain ⟨e, he, -⟩ := T.equilibrium_of_root (t0.trans_le hs.1) (by linarith [hs.2])
    (sub_eq_zero.1 hs0)
  exact ⟨e, he⟩

/-- The auction used against a common threshold: income 1, two blocks of size 1, discounted unit
values 1 and 1/2. Only the continuation value of the government is left free. -/
noncomputable def test (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) : Two where
  n0 := 1
  n1 := 1
  hn0 := one_pos
  hn1 := one_pos
  due := 0
  y := 1
  ω := 0
  q0 := 1
  q1 := 1 / 2
  β := β
  hβ := hβ
  δ := δ
  hδ := hδ

lemma test_low {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (s : ℝ) :
    (test β δ hβ hδ).low s = 3 / 2 + s / 2 := by simp only [low, test]; ring

/-- **No common threshold.** Fix the debt grid, income, the value of debt and the discount factors
of the test auction. For every positive risk aversion, however small, there are logit noise and a
continuation value of the government for which the test auction has at least three equilibria.
For CARA utility it suffices that the noise scale `1 / κ` is below
`(exp (-7 γ / 4) - exp (-9 γ / 4)) / 8`. -/
theorem no_common_threshold_cara {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {γ κ : ℝ}
    (hκ : 8 < κ * (Real.exp (-(7 / 4 * γ)) - Real.exp (-(9 / 4 * γ)))) :
    ∃ ω, ThreeEquilibria ((test β δ hβ hδ).withω ω).eco (logit κ) (cara γ) := by
  refine (test β δ hβ hδ).three_of_feedback_gt (u' := fun c => Real.exp (-(γ * c)))
    (by norm_num [test]) (fun s _ => ⟨hasDerivAt_cara _ _, hasDerivAt_cara _ _⟩)
    (c := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  have h1 : (test β δ hβ hδ).feedback (fun c => Real.exp (-(γ * c))) (1 / 2)
      = (Real.exp (-(7 / 4 * γ)) - Real.exp (-(9 / 4 * γ))) / 2 := by
    unfold feedback
    simp only [test_low]
    simp only [test]
    rw [show γ * (3 / 2 + 1 / 2 / 2) = 7 / 4 * γ by ring,
      show γ * (3 / 2 + 1 / 2 / 2 + 1 / 2 * 1) = 9 / 4 * γ by ring]
    ring
  rw [h1]; linarith

theorem no_common_threshold_crra {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {γ κ : ℝ}
    (hκ : 8 < κ * ((7 / 4 : ℝ) ^ (-γ) - (9 / 4 : ℝ) ^ (-γ))) :
    ∃ ω, ThreeEquilibria ((test β δ hβ hδ).withω ω).eco (logit κ) (crra γ) := by
  refine (test β δ hβ hδ).three_of_feedback_gt (u' := fun c => c ^ (-γ))
    (by norm_num [test]) (fun s hs => ⟨hasDerivAt_crra ?_, hasDerivAt_crra ?_⟩)
    (c := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  · rw [test_low]; linarith [hs.1]
  · rw [test_low]; simp only [test]; linarith [hs.1]
  have h1 : (test β δ hβ hδ).feedback (fun c => c ^ (-γ)) (1 / 2)
      = ((7 / 4 : ℝ) ^ (-γ) - (9 / 4 : ℝ) ^ (-γ)) / 2 := by
    unfold feedback
    simp only [test_low]
    simp only [test]
    rw [show (3 / 2 + 1 / 2 / 2 : ℝ) = 7 / 4 by norm_num,
      show (7 / 4 + 1 / 2 * 1 : ℝ) = 9 / 4 by norm_num]
    ring
  rw [h1]; linarith

/-- The two statements above are never empty: some noise scale works for every `γ > 0`. -/
theorem no_common_threshold {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ κ > 0, (∃ ω, ThreeEquilibria ((test β δ hβ hδ).withω ω).eco (logit κ) (crra γ)) ∧
      ∃ ω, ThreeEquilibria ((test β δ hβ hδ).withω ω).eco (logit κ) (cara γ) := by
  set A := Real.exp (-(7 / 4 * γ)) - Real.exp (-(9 / 4 * γ)) with hA
  set B := (7 / 4 : ℝ) ^ (-γ) - (9 / 4 : ℝ) ^ (-γ) with hB
  have hAp : 0 < A := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have hBp : 0 < B := sub_pos.2
    (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith))
  refine ⟨9 / A + 9 / B, by positivity, no_common_threshold_crra hβ hδ ?_,
    no_common_threshold_cara hβ hδ ?_⟩
  · rw [← hB, add_mul, div_mul_cancel₀ _ hBp.ne']
    have : 0 < 9 / A * B := by positivity
    linarith
  · rw [← hA, add_mul, div_mul_cancel₀ _ hAp.ne']
    have : 0 < 9 / B * A := by positivity
    linarith

end Two

end OR01
