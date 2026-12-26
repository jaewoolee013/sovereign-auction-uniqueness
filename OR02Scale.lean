import OR02SmoothSource
import OR02LongCrra

/-!
# O-R02, the size of the cost shock, and the iteration that finds the equilibrium

* `cost_scale`: one economy, one shape of the cost shock (uniform on `[-a, a]`), only the size `a`
  changes. Below `a₀` there are two Markov equilibria, from `a₁` on there is exactly one.
* `random_cost_iteration`, `long_debt_iteration`: where uniqueness is proved, repeating the joint map
  (values, values of default, bids; with long-term debt also bond values) converges to the equilibrium
  at a geometric rate.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

/-- The uniform law on `[-a, a]`. -/
noncomputable def unif (a : ℝ) : Measure ℝ := ENNReal.ofReal (1 / (2 * a)) • volume.restrict (Set.Icc (-a) a)

lemma unif_prob {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (unif a) := by
  refine ⟨?_⟩
  unfold unif
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * a) * (a - -a) = 1 by field_simp; ring, ENNReal.ofReal_one]

lemma unif_integrable (a : ℝ) : Integrable (fun t : ℝ => t) (unif a) :=
  Integrable.smul_measure (continuous_id.continuousOn (s := Set.Icc (-a) a)).integrableOn_Icc ENNReal.ofReal_ne_top

lemma unif_mean {a : ℝ} (ha : 0 < a) : ∫ t, t ∂(unif a) = 0 := by
  unfold unif
  rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_id]
  simp

lemma unif_small {a ρ : ℝ} (h : a < ρ) : ∀ᵐ t ∂(unif a), |t| < ρ := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (abs_le.2 ht).trans_lt h

lemma unif_slope {a ℓ : ℝ} (hℓ : 0 < ℓ) (h : 1 / (2 * ℓ) ≤ a) (x y : ℝ) (hxy : x ≤ y) :
    (unif a).real (Set.Ioc x y) ≤ ℓ * (y - x) := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h
  have h1 : 1 / (2 * a) ≤ ℓ := by
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith
  unfold unif
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  refine mul_le_mul h1 ?_ measureReal_nonneg hℓ.le
  rw [← Real.volume_real_Ioc_of_le hxy]
  exact ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (Measure.restrict_apply_le _ _)

/-- **Only the size of the cost shock changes.** On every finite debt grid, for logit shocks of any
scale, there is an economy and sizes `0 < a₀ ≤ a₁` such that, for every CRRA coefficient below one
common `ε`: with a cost shock that is uniform on `[-a, a]`, `a < a₀`, the paper's model has two Markov
equilibria that price the last units of debt at `δ` and at `δ (1 - p)`; with `a ≥ a₁` it has exactly
one. -/
theorem cost_scale {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (hB0 : B 0 = 0)
    {κ β δ : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (R : Repeated (Fin (n + 2)) Unit (Fin 2)) (h : Fin 2 → ℝ) (p a₀ a₁ ε : ℝ), 0 < p ∧ p < 1 ∧ 0 < a₀ ∧ a₀ ≤ a₁ ∧
      0 < ε ∧ R.debt = B ∧ R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      (∀ s x b, 1 ≤ R.y s - R.g s x - R.debt b) ∧ ∀ γ, 0 ≤ γ → γ < ε →
        (∀ a, 0 < a → a < a₀ → ∃ (VR VR' : Fin 2 → Fin (n + 2) → ℝ) (VD VD' : Fin 2 → ℝ)
            (q q' : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
            (o o' : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
            R.RandomCostSource h 0 0 (unif a) (Measure.pi fun _ => gumbel κ) (crra γ) VR VD q o ∧
            R.RandomCostSource h 0 0 (unif a) (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' q' o' ∧
            ∀ s i t c c', B (Fin.castSucc (Fin.last n)) < t → t ≤ B (Fin.last (n + 1)) →
              (q s i).bid.IsPriceAt t c → (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ * (1 - p)) ∧
        ∀ a, a₁ ≤ a →
          (∃ VR VD, ∃ (q : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
              (o : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
            R.RandomCostSource h 0 0 (unif a) (Measure.pi fun _ => gumbel κ) (crra γ) VR VD q o) ∧
          ∀ VR VR' VD VD' (q q' : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
            (o o' : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
            R.RandomCostSource h 0 0 (unif a) (Measure.pi fun _ => gumbel κ) (crra γ) VR VD q o →
            R.RandomCostSource h 0 0 (unif a) (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' q' o' →
            VR = VR' ∧ VD = VD' ∧
            (∀ s b, law (Measure.pi fun _ => gumbel κ) (o s b) = law (Measure.pi fun _ => gumbel κ) (o' s b)) ∧
            ∀ s b j t c c', 0 < t → t ≤ R.debt j → (q s b).bid.IsPriceAt t c → (q' s b).bid.IsPriceAt t c' →
              c = c' := by
  obtain ⟨R, h, p, ρ, ℓ, ε, hp0, hp1, hρ, hℓ, hε, e1, e2, e3, e4, e5, H⟩ :=
    default_noise_source hB hB0 hκ hβ hβ1 hδ hδ1
  refine ⟨R, h, p, ρ, max ρ (1 / (2 * ℓ)), ε, hp0, hp1, hρ, le_max_left _ _, hε, e1, e2, e3, e4, e5, fun γ g0 g1 => ?_⟩
  refine ⟨fun a ha haρ => (H γ g0 g1).1 (unif a) (unif_prob ha) (unif_small haρ) (unif_mean ha), fun a ha => ?_⟩
  have ha0 : 0 < a := hρ.trans_le ((le_max_left _ _).trans ha)
  exact (H γ g0 g1).2 (unif a) (unif_prob ha0) (unif_integrable a) (unif_slope hℓ ((le_max_right _ _).trans ha))

section iteration

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype X] [Fintype S] {R : Repeated ι X S}
  {h : S → ℝ} {η : ℝ} {z : ι} {ζ : Measure ℝ} [IsProbabilityMeasure ζ] {κ : ℝ} {u : ℝ → ℝ} {T m ℓ : ℝ}

/-- The point that the joint map works on: values, values of default, and bids times `K`. -/
def pt (K : ℝ) (VR : S → ι → ℝ) (VD : S → ℝ) (P : S → ι → ι → ℝ) : SV ι S := (VR, VD, fun s b k => K * P s b k)

/-- An equilibrium is a fixed point of the joint map. -/
lemma fixed_of_randomCost (H : Tame R η ζ u T m ℓ) {K : ℝ} (hK0 : 0 < K) {VR : S → ι → ℝ} {VD : S → ℝ}
    {P : S → ι → ι → ℝ} {π : S → ι → X → ι → ℝ} (hE : R.RandomCost h η z ζ κ u VR VD P π) :
    SS R h η z ζ κ K u (pt K VR VD P) = pt K VR VD P := by
  rw [fixed_iff H hK0]
  have e1 : (fun s b k => (pt K VR VD P).2.2 s b k / K) = P := by
    funext s b k; exact mul_div_cancel_left₀ _ hK0.ne'
  have e2 : ∀ s b, (fun k => (pt K VR VD P).2.2 s b k / K) = P s b := fun s b => congrFun (congrFun e1 s) b
  have hpi : π = fun s b x j => logit κ ((stg R ζ (pt K VR VD P) s b).val u (P s b) x) j := by
    funext s b x j; exact (hE.auction s b).policy x j
  simp only [e2]
  rw [e1, ← hpi]
  exact hE

/-- **Iteration finds the equilibrium**, one-period debt. Under the condition of `random_cost_unique`,
starting from any values and any bids, `n + 1` rounds of the joint map are within
`((1 + β) / 2) ^ n` times the first distance of the equilibrium (bids are scaled by a constant). -/
theorem random_cost_iteration (H : Tame R η ζ u T m ℓ) (hκ : 0 < κ)
    (hsmall : 4 * R.δ * ℓ * (m * T) * (κ * (m * T) + 2) ≤ 1 - R.β) {VR : S → ι → ℝ} {VD : S → ℝ}
    {P : S → ι → ι → ℝ} {π : S → ι → X → ι → ℝ} (hE : R.RandomCost h η z ζ κ u VR VD P π) {K : ℝ}
    (hK : K = 2 * (m * T) / (1 - R.β)) (e : SV ι S) :
    (∀ n, dist ((SS R h η z ζ κ K u)^[n + 1] e) (pt K VR VD P)
      ≤ ((1 + R.β) / 2) ^ n * dist (SS R h η z ζ κ K u e) (pt K VR VD P)) ∧
    Tendsto (fun n => (SS R h η z ζ κ K u)^[n] e) atTop (𝓝 (pt K VR VD P)) := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos; have hβ := H.β0
  have hK0 : 0 < K := by rw [hK]; positivity
  have hfix := fixed_of_randomCost H hK0 hE
  have hcl : ∀ e : SV ι S, dist (SS R h η z ζ κ K u (SS R h η z ζ κ K u e)) (pt K VR VD P)
      ≤ (1 + R.β) / 2 * dist (SS R h η z ζ κ K u e) (pt K VR VD P) := fun e => by
    have h1 := SS_close (h := h) (η := η) (z := z) (e := SS R h η z ζ κ K u e) (e' := pt K VR VD P) H hκ hK hsmall
      (SS_spread H hκ e)
    rwa [hfix] at h1
  generalize pt K VR VD P = w at hcl ⊢
  generalize SS R h η z ζ κ K u = f at hcl ⊢
  have key : ∀ n, dist (f^[n + 1] e) w ≤ ((1 + R.β) / 2) ^ n * dist (f e) w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (hcl _).trans ?_
      rw [← Function.iterate_succ_apply' f n e, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  refine ⟨key, (tendsto_add_atTop_iff_nat 1).1 (tendsto_iff_dist_tendsto_zero.2 ?_)⟩
  refine squeeze_zero (fun _ => dist_nonneg) key ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 + R.β) / 2) (by linarith) (by linarith [H.β1])).mul_const
    (dist (f e) w)
  rwa [zero_mul] at this

/-- **Iteration finds the equilibrium**, long-term debt. Under the condition of `long_debt_unique`,
the iteration of the joint map that starts at zero converges to the equilibrium. -/
theorem long_debt_iteration {N : ℝ} (H : TameL R η ζ u T N m ℓ) (hκ : 0 < κ)
    (hsmall : 8 * (R.δ * ℓ * (m * T)) * N ^ 4 * (3 * (κ * (m * T)) + 4) ≤ 1 - R.β) {VR : S → ι → ℝ} {VD : S → ℝ}
    {Q : S → ι → ℝ} {P : S → ι → ι → ℝ} {π : S → ι → X → ι → ℝ} (hE : R.RandomCostLong h η z ζ κ u VR VD Q P π)
    {K J : ℝ} (hK : K = 2 * (m * T) / (1 - R.β)) (hJ : J = 4 * K * R.δ) :
    Tendsto (fun n => (LL R h η z ζ κ K J N u)^[n] 0) atTop
      (𝓝 (VR, VD, (fun s b => J * Q s b), fun s b k => K * P s b k)) := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos; have hδ := R.δ_pos; have hℓ := H.ℓ0; have hl := H.lam0
  have hN : 0 < N := one_pos.trans_le H.N1
  have hΛ : (1 - R.lam) * R.δ < 1 := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.2 (not_lt.1 hc))
    linarith [H.N_eq]
  have hK0 : 0 < K := by rw [hK]; positivity
  have hJ0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨F1, F2, F3⟩ := fixed_of_eq (K := K) (J := J) H hK0 hJ0 hE
  set w : LV ι S := (VR, VD, (fun s b => J * Q s b), fun s b k => K * P s b k) with hw
  replace F1 : LL R h η z ζ κ K J N u w = w := F1
  set σ := m * (3 * (N * T)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set W := ℓ * σ * N ^ 2 with hW
  have hWeq : ℓ * σ * N + (1 - R.lam) * R.δ * W = W := by
    have e1 : ℓ * σ * N = ℓ * σ * N * (N * (1 - (1 - R.lam) * R.δ)) := by rw [H.N_eq, mul_one]
    rw [hW]; linear_combination e1
  set c := max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2) with hc
  have hc0 : 0 ≤ c := le_max_of_le_left (by linarith [H.β0])
  have hc1 : c < 1 := max_lt (by linarith [H.β1]) (by linarith)
  have hin : ∀ n, (∀ s i j, |((LL R h η z ζ κ K J N u)^[n] 0).1 s i - ((LL R h η z ζ κ K J N u)^[n] 0).1 s j| ≤ σ) ∧
      ∀ s i j, |qc J N ((LL R h η z ζ κ K J N u)^[n] 0) s i - qc J N ((LL R h η z ζ κ K J N u)^[n] 0) s j| ≤ W := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s i j => ?_, fun s i j => ?_⟩
      · show |(0 : ℝ) - 0| ≤ _
        rw [sub_zero, abs_zero]; exact hσ0
      · show |max 0 (min N ((0 : ℝ) / J)) - max 0 (min N ((0 : ℝ) / J))| ≤ _
        rw [sub_self, abs_zero]; positivity
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨LL_spread H _, fun s i j => ?_⟩
      have h1 := LL_spreadQ (K := K) (κ := κ) H hσ0 ih.1 ih.2 s i j
      rw [hWeq] at h1
      refine (clipN_close _ _).trans (le_trans (le_of_eq ?_) h1)
      unfold LL; simp only
      rw [mul_div_cancel_left₀ _ hJ0.ne', mul_div_cancel_left₀ _ hJ0.ne']
  have hcl : ∀ n, dist (LL R h η z ζ κ K J N u ((LL R h η z ζ κ K J N u)^[n] 0)) w
      ≤ c * dist ((LL R h η z ζ κ K J N u)^[n] 0) w := fun n => by
    have h1 := LL_close (h := h) (η := η) (z := z) (e := (LL R h η z ζ κ K J N u)^[n] 0) (e' := w) H hκ hK hJ hsmall
      (hin n).1 (hin n).2
    rwa [F1] at h1
  clear hin F1
  generalize LL R h η z ζ κ K J N u = f at hcl ⊢
  have key : ∀ n, dist (f^[n] 0) w ≤ c ^ n * dist 0 w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hcl n).trans (mul_le_mul_of_nonneg_left ih hc0)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) key ?_)
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (dist 0 w)
  rwa [zero_mul] at this

end iteration

end OR02
