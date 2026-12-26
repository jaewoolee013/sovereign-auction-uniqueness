import OR02SmoothTools

/-!
# O-R02, the infinite-horizon model with a random cost of default: one equilibrium

The two Markov equilibria of `grid_multiplicity` rest on a default decision that jumps with the value
of repaying. Here the cost of default has a random part whose distribution function has slope at most
`ℓ`. If `ℓ` is small relative to the stakes, the infinite-horizon model has exactly one Markov
equilibrium, for every utility function with bounded slope, for private spending, and for every
probability of re-entry.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

namespace Repeated

/-- Markov equilibrium with one-period debt when default in state `s` yields `VD s + t`, where the
cost shock `t` has law `ζ`, is drawn independently every period and is seen before the default
decision; `P s b` are the bids and `π s b` the choice probabilities at the auction with debt `b` due.
After default the government is excluded; next period it is back in good standing with debt `z` with
probability `η`. -/
structure RandomCost [Nonempty ι] (R : Repeated ι X S) (h : S → ℝ) (η : ℝ) (z : ι) (ζ : Measure ℝ) (κ : ℝ)
    (u : ℝ → ℝ) (VR : S → ι → ℝ) (VD : S → ℝ) (P : S → ι → ι → ℝ) (π : S → ι → X → ι → ℝ) : Prop where
  auction : ∀ s b, IsEquilibrium (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) (logit κ) u (P s b) (π s b)
  repay : ∀ s b, VR s b = ∑ x, R.μ s x * emaxN (Measure.pi fun _ => gumbel κ)
    ((R.stage (wv ζ VR VD) (rp ζ VR VD) s b).val u (P s b) x)
  exclusion : ∀ s, VD s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s
    + R.β * ∑ s', R.pr s s' * (η * wv ζ VR VD s' z + (1 - η) * VD s')

end Repeated

section smooth

variable [Nonempty ι] (R : Repeated ι X S) (h : S → ℝ) (η : ℝ) (z : ι) (ζ : Measure ℝ) (κ K : ℝ) (u : ℝ → ℝ)

/-- Values of repaying, values of default and scaled bids. -/
abbrev SV (ι S : Type*) := (S → ι → ℝ) × (S → ℝ) × (S → ι → ι → ℝ)

/-- Bids cut to `[0, 1]`. -/
noncomputable def cut (K : ℝ) (e : SV ι S) (s : S) (b k : ι) : ℝ := max 0 (min 1 (e.2.2 s b k / K))

/-- The auction that the values `e` generate. -/
noncomputable def stg (e : SV ι S) (s : S) (b : ι) : Economy ι X S :=
  R.stage (wv ζ e.1 e.2.1) (rp ζ e.1 e.2.1) s b

/-- One step of the joint map. -/
noncomputable def SS (e : SV ι S) : SV ι S :=
  (fun s b => ∑ x, R.μ s x * emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e s b).val u (cut K e s b) x),
    fun s => ∑ x, R.μ s x * u (R.y s - R.g s x) - h s
      + R.β * ∑ s', R.pr s s' * (η * wv ζ e.1 e.2.1 s' z + (1 - η) * e.2.1 s'),
    fun s b k => K * (stg R ζ e s b).bidMap (logit κ) u (cut K e s b) k)

variable {R h η z ζ κ K u}

lemma cut_mem (e : SV ι S) (s : S) (b k : ι) : 0 ≤ cut K e s b k ∧ cut K e s b k ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cut_close (hK : 0 < K) {e e' : SV ι S} {D : ℝ} (hD : dist e e' ≤ D) (s : S) (b k : ι) :
    |cut K e s b k - cut K e' s b k| ≤ D / K := by
  refine (clip_close _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hK]
  refine div_le_div_of_nonneg_right ?_ hK.le
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (e.2.2 s b) (e'.2.2 s b) k).trans ((dist_le_pi_dist (e.2.2 s) (e'.2.2 s) b).trans
    ((dist_le_pi_dist e.2.2 e'.2.2 s).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))))

/-- Standing assumptions: one-period debt, debt levels in `[0, T]`, a bounded slope `m` of utility on
the consumption levels that can occur, and slope at most `ℓ` of the distribution of the cost shock. -/
structure Tame (R : Repeated ι X S) (η : ℝ) (ζ : Measure ℝ) (u : ℝ → ℝ) (T m ℓ : ℝ) : Prop where
  lam : R.lam = 1
  debt : ∀ j, 0 ≤ R.debt j ∧ R.debt j ≤ T
  T_pos : 0 < T
  m_pos : 0 < m
  slope : ∀ s x, ∀ c ∈ Set.Icc (R.y s - R.g s x - T) (R.y s - R.g s x + T),
    ∀ c' ∈ Set.Icc (R.y s - R.g s x - T) (R.y s - R.g s x + T), |u c - u c'| ≤ m * |c - c'|
  β0 : 0 ≤ R.β
  β1 : R.β < 1
  δ1 : R.δ ≤ 1
  η0 : 0 ≤ η
  η1 : η ≤ 1
  mean : Integrable (fun t : ℝ => t) ζ
  ℓ0 : 0 ≤ ℓ
  cdf : ∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a)

variable {T m ℓ : ℝ} [IsProbabilityMeasure ζ]

lemma stg_cons (H : Tame R η ζ u T m ℓ) (e : SV ι S) (s : S) (b : ι) {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (x : X) (j : ι) :
    (stg R ζ e s b).cons p x j ∈ Set.Icc (R.y s - R.g s x - T) (R.y s - R.g s x + T) := by
  have h1 := one_rev_mem (E := stg R ζ e s b) H.lam (fun j => (H.debt j).1) hp j
  have h2 : (stg R ζ e s b).cons p x j = R.y s - R.g s x - R.debt b + (stg R ζ e s b).revenue p j := rfl
  have h3 : (stg R ζ e s b).debt j = R.debt j := rfl
  rw [h3] at h1
  rw [h2]
  constructor <;> linarith [h1.1, h1.2, (H.debt b).1, (H.debt b).2, (H.debt j).1, (H.debt j).2]

lemma EV_close {e e' : SV ι S} {D : ℝ} (hζ : Integrable (fun t : ℝ => t) ζ) (hD : dist e e' ≤ D) (s : S)
    (b j : ι) : |(stg R ζ e s b).EV j - (stg R ζ e' s b).EV j| ≤ D := by
  have h1 : ∀ s b, |e.1 s b - e'.1 s b| ≤ D := fun s b => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (e.1 s) (e'.1 s) b).trans ((dist_le_pi_dist e.1 e'.1 s).trans
      ((le_max_left _ _).trans hD))
  have h2 : ∀ s, |e.2.1 s - e'.2.1 s| ≤ D := fun s => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist e.2.1 e'.2.1 s).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have h3 : (stg R ζ e s b).EV j - (stg R ζ e' s b).EV j
      = ∑ s', R.pr s s' * (wv ζ e.1 e.2.1 s' j - wv ζ e'.1 e'.2.1 s' j) := by
    unfold Economy.EV
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [h3]
  exact mean_abs (R.pr_nonneg s) (R.pr_sum s) fun s' => wv_close hζ h1 h2 s' j

lemma EQ_close (H : Tame R η ζ u T m ℓ) {e e' : SV ι S} {D : ℝ} (hD : dist e e' ≤ D) (s : S)
    (b j : ι) : |R.δ * (stg R ζ e s b).EQ j - R.δ * (stg R ζ e' s b).EQ j| ≤ R.δ * (ℓ * (2 * D)) := by
  have h1 : ∀ s b, |e.1 s b - e'.1 s b| ≤ D := fun s b => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (e.1 s) (e'.1 s) b).trans ((dist_le_pi_dist e.1 e'.1 s).trans
      ((le_max_left _ _).trans hD))
  have h2 : ∀ s, |e.2.1 s - e'.2.1 s| ≤ D := fun s => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist e.2.1 e'.2.1 s).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have h3 : (stg R ζ e s b).EQ j - (stg R ζ e' s b).EQ j
      = ∑ s', R.pr s s' * (rp ζ e.1 e.2.1 s' j - rp ζ e'.1 e'.2.1 s' j) := by
    unfold Economy.EQ
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [← mul_sub, h3, abs_mul, abs_of_pos R.δ_pos]
  exact mul_le_mul_of_nonneg_left (mean_abs (R.pr_nonneg s) (R.pr_sum s) fun s' =>
    rp_close H.ℓ0 H.cdf h1 h2 s' j) R.δ_pos.le

lemma EQ_spread (H : Tame R η ζ u T m ℓ) {e : SV ι S} (he : ∀ s i j, |e.1 s i - e.1 s j| ≤ m * (2 * T))
    (s : S) (b i j : ι) :
    R.δ * (stg R ζ e s b).EQ i - R.δ * (stg R ζ e s b).EQ j ≤ R.δ * (ℓ * (m * (2 * T))) := by
  have h3 : (stg R ζ e s b).EQ i - (stg R ζ e s b).EQ j
      = ∑ s', R.pr s s' * (rp ζ e.1 e.2.1 s' i - rp ζ e.1 e.2.1 s' j) := by
    unfold Economy.EQ
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [← mul_sub, h3]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (mean_abs (R.pr_nonneg s) (R.pr_sum s) fun s' =>
    rp_spread H.ℓ0 H.cdf s' (he s' i j))) R.δ_pos.le

lemma stg_val_close (H : Tame R η ζ u T m ℓ) (hK : K = 2 * (m * T) / (1 - R.β)) {e e' : SV ι S} {D : ℝ}
    (hD : dist e e' ≤ D) (s : S) (b : ι) (x : X) (j : ι) :
    |(stg R ζ e s b).val u (cut K e s b) x j - (stg R ζ e' s b).val u (cut K e' s b) x j|
      ≤ (1 + R.β) / 2 * D := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos
  have hK0 : 0 < K := by rw [hK]; positivity
  have hD0 : 0 ≤ D := dist_nonneg.trans hD
  have h1 := H.slope s x _ (stg_cons H e s b (cut_mem (K := K) e s b) x j) _
    (stg_cons H e' s b (cut_mem (K := K) e' s b) x j)
  have h2 : (stg R ζ e s b).cons (cut K e s b) x j - (stg R ζ e' s b).cons (cut K e' s b) x j
      = (stg R ζ e s b).revenue (cut K e s b) j - (stg R ζ e s b).revenue (cut K e' s b) j := by
    show R.y s - R.g s x - R.debt b + (stg R ζ e s b).revenue (cut K e s b) j
      - (R.y s - R.g s x - R.debt b + (stg R ζ e s b).revenue (cut K e' s b) j) = _
    ring
  have h3 := one_rev_close (E := stg R ζ e s b) H.lam (fun j => (H.debt j).1) (cut_close hK0 hD s b) j
  have h4 : D / K * (stg R ζ e s b).debt j ≤ D / K * T :=
    mul_le_mul_of_nonneg_left (H.debt j).2 (div_nonneg hD0 hK0.le)
  have h5 : |u ((stg R ζ e s b).cons (cut K e s b) x j) - u ((stg R ζ e' s b).cons (cut K e' s b) x j)|
      ≤ (1 - R.β) / 2 * D := by
    refine h1.trans ?_
    rw [h2]
    refine (mul_le_mul_of_nonneg_left (h3.trans h4) hm.le).trans (le_of_eq ?_)
    rw [hK]; field_simp
  have h6 := mul_le_mul_of_nonneg_left (abs_le.1 (EV_close (R := R) H.mean hD s b j)).1 H.β0
  have h7 := mul_le_mul_of_nonneg_left (abs_le.1 (EV_close (R := R) H.mean hD s b j)).2 H.β0
  have h8 := abs_le.1 h5
  have h9 : ∀ e : SV ι S, (stg R ζ e s b).val u (cut K e s b) x j
      = u ((stg R ζ e s b).cons (cut K e s b) x j) + R.β * (stg R ζ e s b).EV j := fun _ => rfl
  rw [h9, h9, abs_le]
  constructor <;> linarith [h8.1, h8.2]

/-- Values of repaying differ by at most `2 m T` across debt levels after one step. -/
lemma SS_spread (H : Tame R η ζ u T m ℓ) (hκ : 0 < κ) (e : SV ι S) (s : S) (i j : ι) :
    |(SS R h η z ζ κ K u e).1 s i - (SS R h η z ζ κ K u e).1 s j| ≤ m * (2 * T) := by
  have hint : ∀ j, Integrable (fun ε : ι → ℝ => ε j) (Measure.pi fun _ : ι => gumbel κ) :=
    fun j => integrable_coordinate (integrable_gumbel κ) j
  have h1 : (SS R h η z ζ κ K u e).1 s i - (SS R h η z ζ κ K u e).1 s j
      = ∑ x, R.μ s x * (emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e s i).val u (cut K e s i) x)
        - emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e s j).val u (cut K e s j) x)) := by
    show ∑ x, R.μ s x * _ - ∑ x, R.μ s x * _ = _
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h1]
  refine mean_abs (fun x => (R.μ_pos s x).le) (R.μ_sum s) fun x => emaxN_close hint fun k => ?_
  have h2 := H.slope s x _ (stg_cons H e s i (cut_mem (K := K) e s i) x k) _
    (stg_cons H e s j (cut_mem (K := K) e s j) x k)
  have h3 : (stg R ζ e s i).val u (cut K e s i) x k - (stg R ζ e s j).val u (cut K e s j) x k
      = u ((stg R ζ e s i).cons (cut K e s i) x k) - u ((stg R ζ e s j).cons (cut K e s j) x k) := by
    show u _ + R.β * (stg R ζ e s i).EV k - (u _ + R.β * (stg R ζ e s j).EV k) = _
    have : (stg R ζ e s i).EV k = (stg R ζ e s j).EV k := rfl
    rw [this]; ring
  rw [h3]
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ H.m_pos.le)
  have c1 := stg_cons H e s i (cut_mem (K := K) e s i) x k
  have c2 := stg_cons H e s j (cut_mem (K := K) e s j) x k
  rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-- **One step is a contraction** on values of repaying whose spread is at most `2 m T`. -/
lemma SS_close (H : Tame R η ζ u T m ℓ) (hκ : 0 < κ) (hK : K = 2 * (m * T) / (1 - R.β))
    (hsmall : 4 * R.δ * ℓ * (m * T) * (κ * (m * T) + 2) ≤ 1 - R.β) {e e' : SV ι S}
    (he : ∀ s i j, |e.1 s i - e.1 s j| ≤ m * (2 * T)) :
    dist (SS R h η z ζ κ K u e) (SS R h η z ζ κ K u e') ≤ (1 + R.β) / 2 * dist e e' := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos; have hβ := H.β0; have hδ := R.δ_pos; have hℓ := H.ℓ0
  have hK0 : 0 < K := by rw [hK]; positivity
  set D := dist e e' with hDd
  have hD : dist e e' ≤ D := le_rfl
  have hD0 : 0 ≤ D := dist_nonneg
  have hθ : 0 ≤ (1 + R.β) / 2 * D := by positivity
  have hint : ∀ j, Integrable (fun ε : ι → ℝ => ε j) (Measure.pi fun _ : ι => gumbel κ) :=
    fun j => integrable_coordinate (integrable_gumbel κ) j
  have hv := stg_val_close H hK hD
  have h1 : ∀ s b, |e.1 s b - e'.1 s b| ≤ D := fun s b => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (e.1 s) (e'.1 s) b).trans ((dist_le_pi_dist e.1 e'.1 s).trans (le_max_left _ _))
  have h2 : ∀ s, |e.2.1 s - e'.2.1 s| ≤ D := fun s => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist e.2.1 e'.2.1 s).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff hθ).2 fun s => (dist_pi_le_iff hθ).2 fun b => ?_)
    (max_le ((dist_pi_le_iff hθ).2 fun s => ?_) ((dist_pi_le_iff hθ).2 fun s =>
      (dist_pi_le_iff hθ).2 fun b => (dist_pi_le_iff hθ).2 fun k => ?_))
  · rw [Real.dist_eq]
    have k1 : (SS R h η z ζ κ K u e).1 s b - (SS R h η z ζ κ K u e').1 s b
        = ∑ x, R.μ s x * (emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e s b).val u (cut K e s b) x)
          - emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e' s b).val u (cut K e' s b) x)) := by
      show ∑ x, R.μ s x * _ - ∑ x, R.μ s x * _ = _
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [k1]
    exact mean_abs (fun x => (R.μ_pos s x).le) (R.μ_sum s) fun x => emaxN_close hint (hv s b x)
  · rw [Real.dist_eq]
    have k1 : (SS R h η z ζ κ K u e).2.1 s - (SS R h η z ζ κ K u e').2.1 s
        = R.β * ∑ s', R.pr s s' * (η * (wv ζ e.1 e.2.1 s' z - wv ζ e'.1 e'.2.1 s' z)
          + (1 - η) * (e.2.1 s' - e'.2.1 s')) := by
      show _ + R.β * ∑ s', R.pr s s' * _ - (_ + R.β * ∑ s', R.pr s s' * _) = _
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun _ _ => by ring
    rw [k1, abs_mul, abs_of_nonneg hβ]
    have k2 := mean_abs (R.pr_nonneg s) (R.pr_sum s) (D := D)
      (f := fun s' => η * (wv ζ e.1 e.2.1 s' z - wv ζ e'.1 e'.2.1 s' z) + (1 - η) * (e.2.1 s' - e'.2.1 s'))
      fun s' => by
        have a1 := abs_le.1 (wv_close H.mean h1 h2 s' z)
        have a2 := abs_le.1 (h2 s')
        have η0 := H.η0; have η1 : 0 ≤ 1 - η := by linarith [H.η1]
        rw [abs_le]
        constructor
        · linarith [mul_le_mul_of_nonneg_left a1.1 η0, mul_le_mul_of_nonneg_left a2.1 η1]
        · linarith [mul_le_mul_of_nonneg_left a1.2 η0, mul_le_mul_of_nonneg_left a2.2 η1]
    refine (mul_le_mul_of_nonneg_left k2 hβ).trans (mul_le_mul_of_nonneg_right ?_ hD0)
    linarith [H.β1]
  · rw [Real.dist_eq]
    show |K * _ - K * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hK0]
    have k1 := bidMap_close (E := stg R ζ e s b) (E' := stg R ζ e' s b) hκ.le (u := u) (p := cut K e s b)
      (p' := cut K e' s b) rfl rfl (k := k) rfl (hv s b) (EQ_spread H he s b) (EQ_close H hD s b)
    refine (mul_le_mul_of_nonneg_left k1 hK0.le).trans ?_
    have k2 : K * (R.δ * (ℓ * (m * (2 * T))) * (κ * ((1 + R.β) / 2 * D)) + R.δ * (ℓ * (2 * D)))
        = 4 * R.δ * ℓ * (m * T) * (κ * (m * T) * ((1 + R.β) / 2) + 1) / (1 - R.β) * D := by
      rw [hK]; field_simp; ring
    rw [k2]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    rw [div_le_iff₀ h1β]
    have k3 : 4 * R.δ * ℓ * (m * T) * (κ * (m * T) * ((1 + R.β) / 2) + 1)
        ≤ (1 + R.β) / 2 * (4 * R.δ * ℓ * (m * T) * (κ * (m * T) + 2)) := by
      have : 0 ≤ 4 * R.δ * ℓ * (m * T) * R.β := by positivity
      nlinarith
    exact k3.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))

/-- Equilibria are the fixed points of the joint map. -/
lemma fixed_iff (H : Tame R η ζ u T m ℓ) (hK0 : 0 < K) (e : SV ι S) :
    SS R h η z ζ κ K u e = e ↔ R.RandomCost h η z ζ κ u e.1 e.2.1 (fun s b k => e.2.2 s b k / K)
      (fun s b x j => logit κ ((stg R ζ e s b).val u (fun k => e.2.2 s b k / K) x) j) := by
  have hbid : ∀ (p : ι → ℝ) s b k, 0 ≤ (stg R ζ e s b).bidMap (logit κ) u p k
      ∧ (stg R ζ e s b).bidMap (logit κ) u p k ≤ 1 := fun p s b k => by
    refine avg_mem ((stg R ζ e s b).prod_nonempty k) _ _ (fun w _ => (stg R ζ e s b).weight_pos (logit_pos κ) u p w)
      fun w _ => ?_
    have h1 : 0 ≤ (stg R ζ e s b).EQ w.2 := sum_nonneg fun s' _ =>
      mul_nonneg (R.pr_nonneg s s') (rp_mem (ζ := ζ) e.1 e.2.1 s' w.2).1
    have h2 : (stg R ζ e s b).EQ w.2 ≤ 1 := by
      rw [← R.pr_sum s]
      exact sum_le_sum fun s' _ => mul_le_of_le_one_right (R.pr_nonneg s s') (rp_mem (ζ := ζ) e.1 e.2.1 s' w.2).2
    exact ⟨mul_nonneg R.δ_pos.le h1, mul_le_one₀ H.δ1 h1 h2⟩
  have hcut : (∀ s b k, 0 ≤ e.2.2 s b k / K ∧ e.2.2 s b k / K ≤ 1) →
      cut K e = fun s b k => e.2.2 s b k / K := fun hh => by
    funext s b k; unfold cut; rw [min_eq_right (hh s b k).2, max_eq_right (hh s b k).1]
  constructor
  · intro he
    have e1 : ∀ s b k, e.2.2 s b k / K = (stg R ζ e s b).bidMap (logit κ) u (cut K e s b) k := fun s b k => by
      have h3 := congrFun (congrFun (congrFun (congrArg (fun w => w.2.2) he) s) b) k
      rw [← h3]; exact mul_div_cancel_left₀ _ hK0.ne'
    have e2 := hcut fun s b k => by rw [e1]; exact hbid _ s b k
    refine ⟨fun s b => ((stg R ζ e s b).isEquilibrium_iff (logit_pos κ) u _ _).2 ⟨?_, rfl⟩, fun s b => ?_, fun s => ?_⟩
    · funext k; rw [e1 s b k, e2]
    · have h3 := congrFun (congrFun (congrArg (fun w => w.1) he) s) b
      rw [← h3]
      show ∑ x, R.μ s x * emaxN _ ((stg R ζ e s b).val u (cut K e s b) x) = _
      rw [e2]; rfl
    · have h3 := congrFun (congrArg (fun w => w.2.1) he) s
      exact h3.symm
  · intro he
    have e1 : ∀ s b k, e.2.2 s b k / K = (stg R ζ e s b).bidMap (logit κ) u (fun k => e.2.2 s b k / K) k :=
      fun s b k => congrFun (((stg R ζ e s b).isEquilibrium_iff (logit_pos κ) u _ _).1 (he.auction s b)).1 k
    have e2 := hcut fun s b k => by rw [e1]; exact hbid _ s b k
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext s b
      show ∑ x, R.μ s x * emaxN _ ((stg R ζ e s b).val u (cut K e s b) x) = _
      rw [e2]; exact (he.repay s b).symm
    · funext s; exact (he.exclusion s).symm
    · funext s b k
      show K * (stg R ζ e s b).bidMap (logit κ) u (cut K e s b) k = _
      rw [e2]
      simp only
      rw [← e1 s b k, mul_div_cancel₀ _ hK0.ne']

/-- **One Markov equilibrium in the infinite-horizon model.** One-period debt on any finite set of
debt levels in `[0, T]`, any finite Markov chain of public states, private spending, logit taste
shocks of any scale, utility with slope at most `m` on the relevant consumption levels, and any
probability `η` of re-entry. If the distribution function of the cost of default has slope at most `ℓ`
and `4 δ ℓ m T (κ m T + 2) ≤ 1 - β`, the model has exactly one Markov equilibrium. -/
theorem random_cost_unique (H : Tame R η ζ u T m ℓ) (hκ : 0 < κ)
    (hsmall : 4 * R.δ * ℓ * (m * T) * (κ * (m * T) + 2) ≤ 1 - R.β) :
    ∃! e : (S → ι → ℝ) × (S → ℝ) × (S → ι → ι → ℝ) × (S → ι → X → ι → ℝ),
      R.RandomCost h η z ζ κ u e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos
  set K := 2 * (m * T) / (1 - R.β) with hK
  have hK0 : 0 < K := by positivity
  set A : Set (SV ι S) := {e | ∀ s i j, |e.1 s i - e.1 s j| ≤ m * (2 * T)} with hA
  have hcl : IsClosed A := by
    have : A = ⋂ s, ⋂ i, ⋂ j, {e : SV ι S | |e.1 s i - e.1 s j| ≤ m * (2 * T)} := by
      ext e; simp only [hA, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine isClosed_iInter fun s => isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_le (by fun_prop) continuous_const
  have : CompleteSpace A := hcl.completeSpace_coe
  have : Nonempty A := ⟨⟨0, fun s i j => by
    show |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero]; positivity⟩⟩
  set f : A → A := fun e => ⟨SS R h η z ζ κ K u e.1, fun s i j => SS_spread H hκ e.1 s i j⟩ with hf
  have hcon : ContractingWith ⟨(1 + R.β) / 2, by linarith [H.β0]⟩ f := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => SS_close H hκ rfl hsmall a.2⟩
    exact show (1 + R.β) / 2 < 1 by linarith [H.β1]
  set w := hcon.fixedPoint f with hw
  have hw1 : SS R h η z ζ κ K u w.1 = w.1 := congrArg Subtype.val hcon.fixedPoint_isFixedPt
  refine ⟨(w.1.1, w.1.2.1, fun s b k => w.1.2.2 s b k / K, _), (fixed_iff H hK0 w.1).1 hw1, ?_⟩
  rintro ⟨VR, VD, P, π⟩ he
  simp only at he
  set e : SV ι S := (VR, VD, fun s b k => K * P s b k) with hedef
  have e1 : (fun s b k => e.2.2 s b k / K) = P := by
    funext s b k; exact mul_div_cancel_left₀ _ hK0.ne'
  have hpi : π = fun s b x j => logit κ ((stg R ζ e s b).val u (P s b) x) j := by
    funext s b x j; exact (he.auction s b).policy x j
  have hfix : SS R h η z ζ κ K u e = e := by
    rw [fixed_iff H hK0 e]
    have e2 : ∀ s b, (fun k => e.2.2 s b k / K) = P s b := fun s b => congrFun (congrFun e1 s) b
    simp only [e2]
    rw [e1]
    rw [hpi] at he
    exact he
  have hin : e ∈ A := fun s i j => by rw [← hfix]; exact SS_spread H hκ e s i j
  have hew : (⟨e, hin⟩ : A) = w := hcon.fixedPoint_unique (Subtype.ext hfix)
  have hew' : e = w.1 := congrArg Subtype.val hew
  rw [← hew', hpi]
  have e2 : ∀ s b, (fun k => e.2.2 s b k / K) = P s b := fun s b => congrFun (congrFun e1 s) b
  simp only [e2]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  exact e1.symm

end smooth

end OR02
