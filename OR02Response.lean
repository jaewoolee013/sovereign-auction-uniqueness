import OR01Continuum

/-!
# O-R02, triangular response maps on an interval of debt

An abstract version of the existence and uniqueness argument for continuous debt. A map `R` on bid
schedules whose reaction at unit `z` is bounded by `A` times the bid changes beyond `z` plus `c`
times all bid changes is a contraction in the norm weighted by `phi r`, as soon as `A < r` and
`c (exp (r L) - 1) / r < 1`. The argument does not use how `R` arises.
-/

open MeasureTheory Set Filter Topology

namespace OR02

open OR01 OR01.Auction

/-- Bounds on a response map; `E` supplies the debt interval, the residual debt and the range
`[l, l + D]` of the value of debt. -/
structure Response (E : Auction) (R : (ℝ → ℝ) → ℝ → ℝ) (A c : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  c_nonneg : 0 ≤ c
  adm : ∀ p, E.Admissible p → E.Admissible (R p)
  out : ∀ p z, E.Admissible p → z ∉ Icc E.lo E.hi → R p z = E.l
  diff : ∀ p p', E.Admissible p → E.Admissible p' → ∀ z ∈ Icc E.lo E.hi,
    |R p' z - R p z| ≤ A * E.beyond (fun t => |p' t - p t|) z
      + c * ∫ t in E.lo..E.hi, |p' t - p t|

variable {E : Auction} {R : (ℝ → ℝ) → ℝ → ℝ} {A c r ρ : ℝ} {p p' : ℝ → ℝ}

/-- One step contracts the weighted sup norm. -/
lemma Response.contracts (H : Response E R A c) {K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (h1 : A / r ≤ ρ) (h2 : c * ((Real.exp (r * (E.hi - E.lo)) - 1) / r) ≤ ρ)
    (hp : E.Admissible p) (hp' : E.Admissible p')
    (hb : ∀ t ∈ Icc E.lo E.hi, |p' t - p t| ≤ K * E.phi r t) {z : ℝ} (hz : z ∈ Icc E.lo E.hi) :
    |R p' z - R p z| ≤ K * ρ * E.phi r z := by
  have hle := E.hlo.trans E.hhi
  have mlo : E.lo ∈ Icc E.lo E.hi := ⟨le_rfl, hle⟩
  have mhi : E.hi ∈ Icc E.lo E.hi := ⟨hle, le_rfl⟩
  have hie : IntegrableOn (fun t => |p' t - p t|) (Icc E.lo E.hi) volume :=
    (hp'.integrable.sub hp.integrable).abs
  have right : ∀ x, E.a ≤ x → x ≤ E.hi →
      ∫ t in x..E.hi, |p' t - p t| ≤ K * ((Real.exp (r * (E.hi - x)) - 1) / r) := by
    intro x hx hx'
    rw [← integral_exp_right hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx' (ii hie ⟨E.hlo.trans hx, hx'⟩ mhi)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have := hb t ⟨(E.hlo.trans hx).trans ht.1.le, ht.2.le⟩
    unfold phi at this
    rwa [ite_eq_left (hx.trans ht.1.le)] at this
  have left : ∀ x, E.lo ≤ x → x ≤ E.a →
      ∫ t in E.lo..x, |p' t - p t| ≤ K * ((Real.exp (r * (x - E.lo)) - 1) / r) := by
    intro x hx hx'
    rw [← integral_exp_left hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx (ii hie mlo ⟨hx, hx'.trans E.hhi⟩)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have := hb t ⟨ht.1.le, (ht.2.le.trans hx').trans E.hhi⟩
    unfold phi at this
    rwa [ite_eq_right (not_le.2 (ht.2.trans_le hx'))] at this
  have hφ := one_le_phi (E := E) hr.le hz
  have hB : E.beyond (fun t => |p' t - p t|) z ≤ K * ((E.phi r z - 1) / r) := by
    unfold beyond phi
    split_ifs with ha
    · exact right z ha hz.2
    · exact left z hz.1 (not_le.1 ha).le
  have hS : ∫ t in E.lo..E.hi, |p' t - p t| ≤ K * ((Real.exp (r * (E.hi - E.lo)) - 1) / r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii hie mlo a_mem) (ii hie a_mem mhi)]
    refine (add_le_add (left E.a E.hlo le_rfl) (right E.a le_rfl E.hhi)).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    have e1 : Real.exp (r * (E.hi - E.lo))
        = Real.exp (r * (E.a - E.lo)) * Real.exp (r * (E.hi - E.a)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 := Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.2 E.hlo))
    have e3 := Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.2 E.hhi))
    rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 e3)]
  refine (H.diff p p' hp hp' z hz).trans ?_
  have t1 := mul_le_mul_of_nonneg_left hB H.A_nonneg
  have t2 := mul_le_mul_of_nonneg_left hS H.c_nonneg
  have t3 : A * (K * ((E.phi r z - 1) / r)) = K * (E.phi r z - 1) * (A / r) := by ring
  have t4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK (sub_nonneg.2 hφ))
  have t5 := mul_le_mul_of_nonneg_left h2 hK
  nlinarith

/-- **Uniqueness of the fixed point.** -/
theorem Response.unique (H : Response E R A c) (hr : 0 < r) (hρ1 : ρ < 1) (h1 : A / r ≤ ρ)
    (h2 : c * ((Real.exp (r * (E.hi - E.lo)) - 1) / r) ≤ ρ) (hp : E.Admissible p)
    (hp' : E.Admissible p') (hf : ∀ z ∈ Icc E.lo E.hi, R p z = p z)
    (hf' : ∀ z ∈ Icc E.lo E.hi, R p' z = p' z) : ∀ z ∈ Icc E.lo E.hi, p' z = p z := by
  have hD := E.D_nonneg
  have hρ0 : 0 ≤ ρ := (div_nonneg H.A_nonneg hr.le).trans h1
  have hn : ∀ n : ℕ, ∀ z ∈ Icc E.lo E.hi, |p' z - p z| ≤ E.D * ρ ^ n * E.phi r z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have a1 := hp.2 z hz
      have a2 := hp'.2 z hz
      have a3 : |p' z - p z| ≤ E.D := by
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      rw [pow_zero, mul_one]
      nlinarith [one_le_phi (E := E) hr.le hz]
    | succ n ih =>
      intro z hz
      have := H.contracts hr (by positivity : 0 ≤ E.D * ρ ^ n) h1 h2 hp hp' ih hz
      rw [hf z hz, hf' z hz] at this
      rw [pow_succ, ← mul_assoc]; exact this
  intro z hz
  have hlim : Tendsto (fun n : ℕ => E.D * ρ ^ n * E.phi r z) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul E.D).mul_const (E.phi r z)
    simpa using this
  have := ge_of_tendsto' hlim fun n => hn n z hz
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- **Existence of a fixed point.** -/
theorem Response.exists_fixed (H : Response E R A c) (hr : 0 < r) (hρ1 : ρ < 1) (h1 : A / r ≤ ρ)
    (h2 : c * ((Real.exp (r * (E.hi - E.lo)) - 1) / r) ≤ ρ) :
    ∃ p, E.Admissible p ∧ ∀ z ∈ Icc E.lo E.hi, R p z = p z := by
  have hD := E.D_nonneg
  have hρ0 : 0 ≤ ρ := (div_nonneg H.A_nonneg hr.le).trans h1
  set P : ℕ → ℝ → ℝ := fun n => R^[n] (fun _ => E.l) with hP
  have hPs : ∀ n, P (n + 1) = R (P n) := fun n => by
    simp only [hP]; rw [Function.iterate_succ_apply']
  have hPa : ∀ n, E.Admissible (P n) := by
    intro n
    induction n with
    | zero => exact ⟨measurable_const, fun z _ => ⟨le_rfl, by simp [hP]; exact hD⟩⟩
    | succ n ih => rw [hPs]; exact H.adm _ ih
  have hstep : ∀ n, ∀ z ∈ Icc E.lo E.hi, |P (n + 1) z - P n z| ≤ E.D * ρ ^ n * E.phi r z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have h1 := (hPa 1).2 z hz
      have h2 := (hPa 0).2 z hz
      have h3 : |P (0 + 1) z - P 0 z| ≤ E.D := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [pow_zero, mul_one]
      nlinarith [one_le_phi (E := E) hr.le hz]
    | succ n ih =>
      intro z hz
      have := H.contracts hr (by positivity : 0 ≤ E.D * ρ ^ n) h1 h2 (hPa n) (hPa (n + 1)) ih hz
      rw [← hPs, ← hPs] at this
      rw [pow_succ, ← mul_assoc]
      exact this
  set Φ := Real.exp (r * (E.hi - E.lo)) with hΦ
  have hΦ0 : 0 < Φ := Real.exp_pos _
  have hout : ∀ z, z ∉ Icc E.lo E.hi → ∀ n, P n z = E.l := by
    intro z hz n
    cases n with
    | zero => rfl
    | succ n => rw [hPs]; exact H.out _ z (hPa n) hz
  have hgeo : ∀ z n, dist (P n z) (P (n + 1) z) ≤ E.D * Φ * ρ ^ n := by
    intro z n
    rw [dist_comm, Real.dist_eq]
    by_cases hz : z ∈ Icc E.lo E.hi
    · refine (hstep n z hz).trans ?_
      have := mul_le_mul_of_nonneg_left (phi_le (E := E) hr.le hz) (by positivity : 0 ≤ E.D * ρ ^ n)
      linarith
    · rw [hout z hz, hout z hz, sub_self, abs_zero]; positivity
  have hlim : ∀ z, ∃ y, Tendsto (fun n => P n z) atTop (𝓝 y) := fun z =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ (E.D * Φ) hρ1 (hgeo z))
  choose p hp using hlim
  have hpa : E.Admissible p := by
    refine ⟨measurable_of_tendsto_metrizable (fun n => (hPa n).1) (tendsto_pi_nhds.2 hp),
      fun z hz => ⟨ge_of_tendsto' (hp z) fun n => ((hPa n).2 z hz).1,
        le_of_tendsto' (hp z) fun n => ((hPa n).2 z hz).2⟩⟩
  have hdist : ∀ n z, |p z - P n z| ≤ E.D * Φ * ρ ^ n / (1 - ρ) := fun n z => by
    have := dist_le_of_le_geometric_of_tendsto ρ (E.D * Φ) hρ1 (hgeo z) (hp z) n
    rwa [dist_comm, Real.dist_eq] at this
  refine ⟨p, hpa, fun z hz => ?_⟩
  refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 (hp z))
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : 0 ≤ 1 - ρ := by linarith
  have hb : ∀ n, dist (P (n + 1) z) (R p z) ≤ E.D * Φ / (1 - ρ) * ρ * E.phi r z * ρ ^ n := by
    intro n
    rw [dist_comm, Real.dist_eq, hPs]
    have := H.contracts hr (K := E.D * Φ * ρ ^ n / (1 - ρ)) (by positivity) h1 h2 (hPa n) hpa
      (fun t ht => (hdist n t).trans (le_mul_of_one_le_right (by positivity)
        (one_le_phi (E := E) hr.le ht))) hz
    refine this.trans (le_of_eq ?_)
    ring
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul
    (E.D * Φ / (1 - ρ) * ρ * E.phi r z)
  simpa using this

/-- The rates exist when `A = κ m D / 4`, `c = κ h D / 4` and `h (exp (κ m D L / 4) - 1) < m`. -/
lemma exists_rate {κ m h D L : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hsmall : h * (Real.exp (κ * m * D * L / 4) - 1) < m) :
    ∃ r ρ, 0 < r ∧ ρ < 1 ∧ κ * m * D / 4 / r ≤ ρ ∧
      κ * h * D / 4 * ((Real.exp (r * L) - 1) / r) ≤ ρ := by
  set A := κ * m * D / 4 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨r, hrA, hr⟩ : ∃ r, A < r ∧ h * (Real.exp (r * L) - 1) < m := by
    have hc : ContinuousAt (fun r => h * (Real.exp (r * L) - 1)) A := by fun_prop
    have h0 : h * (Real.exp (A * L) - 1) < m := by
      rw [show A * L = κ * m * D * L / 4 by rw [hA]; ring]; exact hsmall
    have h1 := (hc.eventually (gt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Ioi A))
    obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  have hr0 : 0 < r := hA0.trans_lt hrA
  refine ⟨r, max (A / r) (κ * h * D / 4 * ((Real.exp (r * L) - 1) / r)), hr0, max_lt
    ((div_lt_one hr0).2 hrA) ?_, le_max_left _ _, le_max_right _ _⟩
  have e : κ * h * D / 4 * ((Real.exp (r * L) - 1) / r) * m
      = A / r * (h * (Real.exp (r * L) - 1)) := by rw [hA]; ring
  have h1 : A / r ≤ 1 := (div_le_one hr0).2 hrA.le
  have h2 : 0 ≤ h * (Real.exp (r * L) - 1) :=
    mul_nonneg hh (by linarith [Real.one_le_exp (mul_nonneg hr0.le hL)])
  have h3 : κ * h * D / 4 * ((Real.exp (r * L) - 1) / r) * m < 1 * m := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  exact lt_of_mul_lt_mul_right h3 hm.le

end OR02
