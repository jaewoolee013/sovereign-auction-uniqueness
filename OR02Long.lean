import OR02LongTools

/-!
# O-R02, the infinite-horizon model with long-term debt: one equilibrium when default is random enough

The model of Section 3 of the paper: a share `λ` of the debt matures every period, the price of the
remaining debt is an equilibrium object, government spending is private, the public state follows a
finite Markov chain, and the debt levels are any finite set in `[0, T]`. If the distribution of the
cost of default is flat enough, there is exactly one Markov equilibrium. The bound does not involve
the number of debt levels or of states.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

namespace Repeated

/-- Markov equilibrium with long-term debt and a random cost of default. `Q s b` is the value of a
unit of debt before the default decision: after repayment it pays the coupon one, and the share
`1 - λ` that does not mature is worth its expected discounted value after the auction. -/
structure RandomCostLong [Nonempty ι] (R : Repeated ι X S) (h : S → ℝ) (η : ℝ) (z : ι) (ζ : Measure ℝ)
    (κ : ℝ) (u : ℝ → ℝ) (VR : S → ι → ℝ) (VD : S → ℝ) (Q : S → ι → ℝ) (P : S → ι → ι → ℝ)
    (π : S → ι → X → ι → ℝ) : Prop where
  auction : ∀ s b, IsEquilibrium (R.stage (wv ζ VR VD) Q s b) (logit κ) u (P s b) (π s b)
  repay : ∀ s b, VR s b = ∑ x, R.μ s x * emaxN (Measure.pi fun _ => gumbel κ)
    ((R.stage (wv ζ VR VD) Q s b).val u (P s b) x)
  exclusion : ∀ s, VD s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s
    + R.β * ∑ s', R.pr s s' * (η * wv ζ VR VD s' z + (1 - η) * VD s')
  lender : ∀ s b, Q s b = rp ζ VR VD s b * (1 + (1 - R.lam) *
    ∑ x, R.μ s x * ∑ j, π s b x j * (R.δ * (R.stage (wv ζ VR VD) Q s b).EQ j))

/-- With one-period debt this is the model of `RandomCost`. -/
lemma randomCostLong_one [Nonempty ι] {R : Repeated ι X S} (hl : R.lam = 1) {h : S → ℝ} {η : ℝ} {z : ι}
    {ζ : Measure ℝ} {κ : ℝ} {u : ℝ → ℝ} {VR : S → ι → ℝ} {VD : S → ℝ} {Q : S → ι → ℝ} {P : S → ι → ι → ℝ}
    {π : S → ι → X → ι → ℝ} :
    R.RandomCostLong h η z ζ κ u VR VD Q P π ↔ Q = rp ζ VR VD ∧ R.RandomCost h η z ζ κ u VR VD P π := by
  constructor
  · rintro ⟨a, b, c, d⟩
    have hQ : Q = rp ζ VR VD := by
      funext s i; rw [d s i, hl, sub_self, zero_mul, add_zero, mul_one]
    subst hQ
    exact ⟨rfl, a, b, c⟩
  · rintro ⟨rfl, a, b, c⟩
    exact ⟨a, b, c, fun s i => by rw [hl, sub_self, zero_mul, add_zero, mul_one]⟩

end Repeated

/-- Standing assumptions. `N = 1 / (1 - δ (1 - λ))` is the value of a bond that is never defaulted
on, `[0, T]` contains the debt levels, `m` bounds the slope of utility on the consumption levels that
can occur, and `ℓ` the slope of the distribution function of the cost shock. -/
structure TameL (R : Repeated ι X S) (η : ℝ) (ζ : Measure ℝ) (u : ℝ → ℝ) (T N m ℓ : ℝ) : Prop where
  lam0 : 0 ≤ 1 - R.lam
  lam1 : 1 - R.lam ≤ 1
  N_eq : N * (1 - (1 - R.lam) * R.δ) = 1
  N1 : 1 ≤ N
  debt : ∀ j, 0 ≤ R.debt j ∧ R.debt j ≤ T
  T_pos : 0 < T
  m_pos : 0 < m
  slope : ∀ s x, ∀ c ∈ Set.Icc (R.y s - R.g s x - (1 + N) * T) (R.y s - R.g s x + N * T),
    ∀ c' ∈ Set.Icc (R.y s - R.g s x - (1 + N) * T) (R.y s - R.g s x + N * T), |u c - u c'| ≤ m * |c - c'|
  β0 : 0 ≤ R.β
  β1 : R.β < 1
  δ1 : R.δ ≤ 1
  η0 : 0 ≤ η
  η1 : η ≤ 1
  mean : Integrable (fun t : ℝ => t) ζ
  ℓ0 : 0 ≤ ℓ
  cdf : ∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a)

/-- Values of repaying, values of default, scaled bond values and scaled bids. -/
abbrev LV (ι S : Type*) := (S → ι → ℝ) × (S → ℝ) × (S → ι → ℝ) × (S → ι → ι → ℝ)

section long

variable [Nonempty ι] (R : Repeated ι X S) (h : S → ℝ) (η : ℝ) (z : ι) (ζ : Measure ℝ) (κ K J N : ℝ) (u : ℝ → ℝ)

/-- Bond values and bids cut to `[0, N]`; `J` and `K` are the scales. -/
noncomputable def qc (J N : ℝ) (e : LV ι S) (s : S) (b : ι) : ℝ := max 0 (min N (e.2.2.1 s b / J))

noncomputable def pc (K N : ℝ) (e : LV ι S) (s : S) (b k : ι) : ℝ := max 0 (min N (e.2.2.2 s b k / K))

/-- The auction that the values and bond values generate. -/
noncomputable def lst (e : LV ι S) (s : S) (b : ι) : Economy ι X S :=
  R.stage (wv ζ e.1 e.2.1) (qc J N e) s b

/-- One step of the joint map. -/
noncomputable def LL (e : LV ι S) : LV ι S :=
  (fun s b => ∑ x, R.μ s x * emaxN (Measure.pi fun _ => gumbel κ) ((lst R ζ J N e s b).val u (pc K N e s b) x),
    fun s => ∑ x, R.μ s x * u (R.y s - R.g s x) - h s
      + R.β * ∑ s', R.pr s s' * (η * wv ζ e.1 e.2.1 s' z + (1 - η) * e.2.1 s'),
    fun s b => J * (rp ζ e.1 e.2.1 s b * (1 + (1 - R.lam) * after (lst R ζ J N e s b) κ u (pc K N e s b))),
    fun s b k => K * (lst R ζ J N e s b).bidMap (logit κ) u (pc K N e s b) k)

variable {R h η z ζ κ K J N u} {T m ℓ : ℝ} [IsProbabilityMeasure ζ]

lemma qc_mem (hN : 0 ≤ N) (e : LV ι S) (s : S) (b : ι) : 0 ≤ qc J N e s b ∧ qc J N e s b ≤ N :=
  ⟨le_max_left _ _, max_le hN (min_le_left _ _)⟩

lemma pc_mem (hN : 0 ≤ N) (e : LV ι S) (s : S) (b k : ι) : 0 ≤ pc K N e s b k ∧ pc K N e s b k ≤ N :=
  ⟨le_max_left _ _, max_le hN (min_le_left _ _)⟩

section dists

variable {e e' : LV ι S} {D : ℝ} (hD : dist e e' ≤ D)

include hD

lemma d1 (s : S) (b : ι) : |e.1 s b - e'.1 s b| ≤ D := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (e.1 s) (e'.1 s) b).trans ((dist_le_pi_dist e.1 e'.1 s).trans
    ((le_max_left _ _).trans hD))

lemma d2 (s : S) : |e.2.1 s - e'.2.1 s| ≤ D := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist e.2.1 e'.2.1 s).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hD))

lemma d3 (hJ : 0 < J) (s : S) (b : ι) : |qc J N e s b - qc J N e' s b| ≤ D / J := by
  refine (clipN_close _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hJ]
  refine div_le_div_of_nonneg_right ?_ hJ.le
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (e.2.2.1 s) (e'.2.2.1 s) b).trans ((dist_le_pi_dist e.2.2.1 e'.2.2.1 s).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))))

lemma d4 (hK : 0 < K) (s : S) (b k : ι) : |pc K N e s b k - pc K N e' s b k| ≤ D / K := by
  refine (clipN_close _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hK]
  refine div_le_div_of_nonneg_right ?_ hK.le
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (e.2.2.2 s b) (e'.2.2.2 s b) k).trans ((dist_le_pi_dist (e.2.2.2 s) (e'.2.2.2 s) b).trans
    ((dist_le_pi_dist e.2.2.2 e'.2.2.2 s).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hD)))))

end dists

lemma lst_cons (H : TameL R η ζ u T N m ℓ) (e : LV ι S) (s : S) (b : ι) {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ N) (x : X) (j : ι) :
    (lst R ζ J N e s b).cons p x j ∈ Set.Icc (R.y s - R.g s x - (1 + N) * T) (R.y s - R.g s x + N * T) := by
  have hN : 0 ≤ N := zero_le_one.trans H.N1
  have h1 := abs_le.1 (long_rev_abs (E := lst R ζ J N e s b) H.lam0 H.lam1 H.debt (H.debt b) hN hp j)
  have h2 : (lst R ζ J N e s b).cons p x j = R.y s - R.g s x - R.debt b + (lst R ζ J N e s b).revenue p j := rfl
  rw [h2]
  constructor <;> linarith [h1.1, h1.2, (H.debt b).1, (H.debt b).2]

lemma lst_EV_close {e e' : LV ι S} {D : ℝ} (hζ : Integrable (fun t : ℝ => t) ζ) (hD : dist e e' ≤ D) (s : S)
    (b j : ι) : |(lst R ζ J N e s b).EV j - (lst R ζ J N e' s b).EV j| ≤ D := by
  have h3 : (lst R ζ J N e s b).EV j - (lst R ζ J N e' s b).EV j
      = ∑ s', R.pr s s' * (wv ζ e.1 e.2.1 s' j - wv ζ e'.1 e'.2.1 s' j) := by
    unfold Economy.EV
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [h3]
  exact mean_abs (R.pr_nonneg s) (R.pr_sum s) fun s' => wv_close hζ (d1 hD) (d2 hD) s' j

lemma lst_EQ_close {e e' : LV ι S} {D : ℝ} (hJ : 0 < J) (hD : dist e e' ≤ D) (s : S) (b j : ι) :
    |(lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ j - (lst R ζ J N e' s b).δ * (lst R ζ J N e' s b).EQ j|
      ≤ R.δ * (D / J) := by
  have h3 : (lst R ζ J N e s b).EQ j - (lst R ζ J N e' s b).EQ j
      = ∑ s', R.pr s s' * (qc J N e s' j - qc J N e' s' j) := by
    unfold Economy.EQ
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  show |R.δ * _ - R.δ * _| ≤ _
  rw [← mul_sub, h3, abs_mul, abs_of_pos R.δ_pos]
  exact mul_le_mul_of_nonneg_left (mean_abs (R.pr_nonneg s) (R.pr_sum s) fun s' => d3 hD hJ s' j) R.δ_pos.le

lemma lst_EQ_spread {e : LV ι S} {W : ℝ} (he : ∀ s i j, |qc J N e s i - qc J N e s j| ≤ W) (s : S) (b i j : ι) :
    (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ i - (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ j
      ≤ R.δ * W := by
  have h3 : (lst R ζ J N e s b).EQ i - (lst R ζ J N e s b).EQ j
      = ∑ s', R.pr s s' * (qc J N e s' i - qc J N e s' j) := by
    unfold Economy.EQ
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  show R.δ * _ - R.δ * _ ≤ _
  rw [← mul_sub, h3]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (mean_abs (R.pr_nonneg s) (R.pr_sum s) fun s' =>
    he s' i j)) R.δ_pos.le

lemma lst_EQ_mem (hN : 0 ≤ N) (e : LV ι S) (s : S) (b j : ι) :
    0 ≤ (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ j
      ∧ (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ j ≤ R.δ * N := by
  have h1 := mean_mem (R.pr_nonneg s) (R.pr_sum s) fun s' => qc_mem (J := J) hN e s' j
  exact ⟨mul_nonneg R.δ_pos.le h1.1, mul_le_mul_of_nonneg_left h1.2 R.δ_pos.le⟩

lemma lst_val_close (H : TameL R η ζ u T N m ℓ) (hK : K = 2 * (m * T) / (1 - R.β)) {e e' : LV ι S} {D : ℝ}
    (hD : dist e e' ≤ D) (s : S) (b : ι) (x : X) (j : ι) :
    |(lst R ζ J N e s b).val u (pc K N e s b) x j - (lst R ζ J N e' s b).val u (pc K N e' s b) x j|
      ≤ (1 + R.β) / 2 * D := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos
  have hN : 0 ≤ N := zero_le_one.trans H.N1
  have hK0 : 0 < K := by rw [hK]; positivity
  have hD0 : 0 ≤ D := dist_nonneg.trans hD
  have h1 := H.slope s x _ (lst_cons (J := J) H e s b (pc_mem (K := K) hN e s b) x j) _
    (lst_cons (J := J) H e' s b (pc_mem (K := K) hN e' s b) x j)
  have h2 : (lst R ζ J N e s b).cons (pc K N e s b) x j - (lst R ζ J N e' s b).cons (pc K N e' s b) x j
      = (lst R ζ J N e s b).revenue (pc K N e s b) j - (lst R ζ J N e s b).revenue (pc K N e' s b) j := by
    show R.y s - R.g s x - R.debt b + (lst R ζ J N e s b).revenue (pc K N e s b) j
      - (R.y s - R.g s x - R.debt b + (lst R ζ J N e s b).revenue (pc K N e' s b) j) = _
    ring
  have h3 := long_rev_close (E := lst R ζ J N e s b) H.lam0 H.lam1 H.debt (H.debt b)
    (div_nonneg hD0 hK0.le) (d4 (N := N) hD hK0 s b) j
  have h5 : |u ((lst R ζ J N e s b).cons (pc K N e s b) x j) - u ((lst R ζ J N e' s b).cons (pc K N e' s b) x j)|
      ≤ (1 - R.β) / 2 * D := by
    refine h1.trans ?_
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h3 hm.le).trans (le_of_eq ?_)
    rw [hK]; field_simp
  have h6 := mul_le_mul_of_nonneg_left (abs_le.1 (lst_EV_close (R := R) (J := J) (N := N) H.mean hD s b j)).1 H.β0
  have h7 := mul_le_mul_of_nonneg_left (abs_le.1 (lst_EV_close (R := R) (J := J) (N := N) H.mean hD s b j)).2 H.β0
  have h8 := abs_le.1 h5
  have h9 : ∀ e : LV ι S, (lst R ζ J N e s b).val u (pc K N e s b) x j
      = u ((lst R ζ J N e s b).cons (pc K N e s b) x j) + R.β * (lst R ζ J N e s b).EV j := fun _ => rfl
  rw [h9, h9, abs_le]
  constructor <;> linarith [h8.1, h8.2]

/-- Values of repaying differ by at most `3 m N T` across debt levels after one step. -/
lemma LL_spread (H : TameL R η ζ u T N m ℓ) (e : LV ι S) (s : S) (i j : ι) :
    |(LL R h η z ζ κ K J N u e).1 s i - (LL R h η z ζ κ K J N u e).1 s j| ≤ m * (3 * (N * T)) := by
  have hN : 0 ≤ N := zero_le_one.trans H.N1
  have hint : ∀ j, Integrable (fun ε : ι → ℝ => ε j) (Measure.pi fun _ : ι => gumbel κ) :=
    fun j => integrable_coordinate (integrable_gumbel κ) j
  have h1 : (LL R h η z ζ κ K J N u e).1 s i - (LL R h η z ζ κ K J N u e).1 s j
      = ∑ x, R.μ s x * (emaxN (Measure.pi fun _ => gumbel κ) ((lst R ζ J N e s i).val u (pc K N e s i) x)
        - emaxN (Measure.pi fun _ => gumbel κ) ((lst R ζ J N e s j).val u (pc K N e s j) x)) := by
    show ∑ x, R.μ s x * _ - ∑ x, R.μ s x * _ = _
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h1]
  refine mean_abs (fun x => (R.μ_pos s x).le) (R.μ_sum s) fun x => emaxN_close hint fun k => ?_
  have c1 := lst_cons (J := J) H e s i (pc_mem (K := K) hN e s i) x k
  have c2 := lst_cons (J := J) H e s j (pc_mem (K := K) hN e s j) x k
  have h3 : (lst R ζ J N e s i).val u (pc K N e s i) x k - (lst R ζ J N e s j).val u (pc K N e s j) x k
      = u ((lst R ζ J N e s i).cons (pc K N e s i) x k) - u ((lst R ζ J N e s j).cons (pc K N e s j) x k) := by
    show u _ + R.β * (lst R ζ J N e s i).EV k - (u _ + R.β * (lst R ζ J N e s j).EV k) = _
    have : (lst R ζ J N e s i).EV k = (lst R ζ J N e s j).EV k := rfl
    rw [this]; ring
  rw [h3]
  refine (H.slope s x _ c1 _ c2).trans (mul_le_mul_of_nonneg_left ?_ H.m_pos.le)
  have : 1 * T ≤ N * T := mul_le_mul_of_nonneg_right H.N1 H.T_pos.le
  rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-- Spread of the new bond values. -/
lemma LL_spreadQ (H : TameL R η ζ u T N m ℓ) {e : LV ι S} {σ W : ℝ} (hσ : 0 ≤ σ)
    (h1 : ∀ s i j, |e.1 s i - e.1 s j| ≤ σ) (h2 : ∀ s i j, |qc J N e s i - qc J N e s j| ≤ W) (s : S) (i j : ι) :
    |rp ζ e.1 e.2.1 s i * (1 + (1 - R.lam) * after (lst R ζ J N e s i) κ u (pc K N e s i))
      - rp ζ e.1 e.2.1 s j * (1 + (1 - R.lam) * after (lst R ζ J N e s j) κ u (pc K N e s j))|
      ≤ ℓ * σ * N + (1 - R.lam) * R.δ * W := by
  have hN : 0 ≤ N := zero_le_one.trans H.N1
  have hl := H.lam0
  set X1 := after (lst R ζ J N e s i) κ u (pc K N e s i) with hX1
  set X2 := after (lst R ζ J N e s j) κ u (pc K N e s j) with hX2
  obtain ⟨k, -, hk⟩ := exists_min_image univ (fun k => R.δ * (lst R ζ J N e s i).EQ k) univ_nonempty
  have hx : ∀ b, R.δ * (lst R ζ J N e s i).EQ k ≤ after (lst R ζ J N e s b) κ u (pc K N e s b) ∧
      after (lst R ζ J N e s b) κ u (pc K N e s b) ≤ R.δ * (lst R ζ J N e s i).EQ k + R.δ * W := fun b =>
    after_mem fun l => ⟨hk l (mem_univ l), by
      have : (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ l - (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ k
        ≤ R.δ * W := lst_EQ_spread h2 s b l k
      have e1 : (lst R ζ J N e s b).δ * (lst R ζ J N e s b).EQ k = R.δ * (lst R ζ J N e s i).EQ k := rfl
      linarith⟩
  have hX : |X1 - X2| ≤ R.δ * W := by
    rw [abs_le]; constructor <;> linarith [(hx i).1, (hx i).2, (hx j).1, (hx j).2]
  have hX1m : 0 ≤ X1 ∧ X1 ≤ R.δ * N := after_mem fun l => lst_EQ_mem hN e s i l
  have hr := rp_spread H.ℓ0 H.cdf (VD := e.2.1) s (h1 s i j)
  have hr2 := rp_mem (ζ := ζ) e.1 e.2.1 s j
  have e1 : rp ζ e.1 e.2.1 s i * (1 + (1 - R.lam) * X1) - rp ζ e.1 e.2.1 s j * (1 + (1 - R.lam) * X2)
      = (rp ζ e.1 e.2.1 s i - rp ζ e.1 e.2.1 s j) * (1 + (1 - R.lam) * X1)
        + rp ζ e.1 e.2.1 s j * ((1 - R.lam) * (X1 - X2)) := by ring
  have hf : 0 ≤ 1 + (1 - R.lam) * X1 := by have := mul_nonneg hl hX1m.1; linarith
  have hf2 : 1 + (1 - R.lam) * X1 ≤ N := by
    have := mul_le_mul_of_nonneg_left hX1m.2 hl
    have := H.N_eq; linarith
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hf]
    exact mul_le_mul hr hf2 hf (mul_nonneg H.ℓ0 hσ)
  · rw [abs_mul, abs_of_nonneg hr2.1, abs_mul, abs_of_nonneg hl, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hl (abs_nonneg _)) hr2.2).trans (mul_le_mul_of_nonneg_left hX hl)

/-- The numbers behind the contraction. -/
lemma long_numbers {X1 X2 N β : ℝ} (h1 : 0 ≤ X1) (h2 : 0 ≤ X2) (hN : 1 ≤ N)
    (hs : 8 * X1 * N ^ 4 * (3 * X2 + 4) ≤ 1 - β) :
    24 * X1 * X2 * N ^ 3 ≤ 1 - β ∧ 32 * X1 * N ^ 2 + 24 * X1 * X2 * N ^ 4 ≤ 1 - β := by
  have hN0 : 0 ≤ N := by linarith
  have k1 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
  have k2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
  have a1 : 0 ≤ X1 * X2 := mul_nonneg h1 h2
  have b1 := mul_le_mul_of_nonneg_left k1 a1
  have b2 := mul_le_mul_of_nonneg_left k2 h1
  have b3 : 0 ≤ X1 * N ^ 4 := by positivity
  constructor <;> nlinarith

/-- **One step is a contraction** on the region where values and bond values vary little with debt. -/
lemma LL_close (H : TameL R η ζ u T N m ℓ) (hκ : 0 < κ) (hK : K = 2 * (m * T) / (1 - R.β)) (hJ : J = 4 * K * R.δ)
    (hsmall : 8 * (R.δ * ℓ * (m * T)) * N ^ 4 * (3 * (κ * (m * T)) + 4) ≤ 1 - R.β) {e e' : LV ι S}
    (h1 : ∀ s i j, |e.1 s i - e.1 s j| ≤ m * (3 * (N * T)))
    (h2 : ∀ s i j, |qc J N e s i - qc J N e s j| ≤ ℓ * (m * (3 * (N * T))) * N ^ 2) :
    dist (LL R h η z ζ κ K J N u e) (LL R h η z ζ κ K J N u e')
      ≤ max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2) * dist e e' := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos; have hβ := H.β0; have hδ := R.δ_pos; have hℓ := H.ℓ0
  have hN : 0 < N := one_pos.trans_le H.N1
  have hl := H.lam0
  have hK0 : 0 < K := by rw [hK]; positivity
  have hJ0 : 0 < J := by rw [hJ]; positivity
  set D := dist e e' with hDd
  have hD : dist e e' ≤ D := le_rfl
  have hD0 : 0 ≤ D := dist_nonneg
  have hθ1 : (1 + R.β) / 2 * D ≤ max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2) * D :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  have hθ2 : (1 + (1 - R.lam) * R.δ) / 2 * D ≤ max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2) * D :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hD0
  have hθ : 0 ≤ max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2) * D := by
    refine le_trans ?_ hθ1; positivity
  have hint : ∀ j, Integrable (fun ε : ι → ℝ => ε j) (Measure.pi fun _ : ι => gumbel κ) :=
    fun j => integrable_coordinate (integrable_gumbel κ) j
  have hv := lst_val_close (J := J) H hK hD
  obtain ⟨n1, n2⟩ := long_numbers (X1 := R.δ * ℓ * (m * T)) (X2 := κ * (m * T)) (by positivity) (by positivity)
    H.N1 hsmall
  set W := ℓ * (m * (3 * (N * T))) * N ^ 2 with hW
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff hθ).2 fun s => (dist_pi_le_iff hθ).2 fun b => ?_)
    (max_le ((dist_pi_le_iff hθ).2 fun s => ?_) (max_le ((dist_pi_le_iff hθ).2 fun s =>
      (dist_pi_le_iff hθ).2 fun b => ?_) ((dist_pi_le_iff hθ).2 fun s =>
      (dist_pi_le_iff hθ).2 fun b => (dist_pi_le_iff hθ).2 fun k => ?_)))
  · refine le_trans ?_ hθ1
    rw [Real.dist_eq]
    have k1 : (LL R h η z ζ κ K J N u e).1 s b - (LL R h η z ζ κ K J N u e').1 s b
        = ∑ x, R.μ s x * (emaxN (Measure.pi fun _ => gumbel κ) ((lst R ζ J N e s b).val u (pc K N e s b) x)
          - emaxN (Measure.pi fun _ => gumbel κ) ((lst R ζ J N e' s b).val u (pc K N e' s b) x)) := by
      show ∑ x, R.μ s x * _ - ∑ x, R.μ s x * _ = _
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [k1]
    exact mean_abs (fun x => (R.μ_pos s x).le) (R.μ_sum s) fun x => emaxN_close hint (hv s b x)
  · refine le_trans ?_ hθ1
    rw [Real.dist_eq]
    have k1 : (LL R h η z ζ κ K J N u e).2.1 s - (LL R h η z ζ κ K J N u e').2.1 s
        = R.β * ∑ s', R.pr s s' * (η * (wv ζ e.1 e.2.1 s' z - wv ζ e'.1 e'.2.1 s' z)
          + (1 - η) * (e.2.1 s' - e'.2.1 s')) := by
      show _ + R.β * ∑ s', R.pr s s' * _ - (_ + R.β * ∑ s', R.pr s s' * _) = _
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun _ _ => by ring
    rw [k1, abs_mul, abs_of_nonneg hβ]
    have k2 := mean_abs (R.pr_nonneg s) (R.pr_sum s) (D := D)
      (f := fun s' => η * (wv ζ e.1 e.2.1 s' z - wv ζ e'.1 e'.2.1 s' z) + (1 - η) * (e.2.1 s' - e'.2.1 s'))
      fun s' => by
        have a1 := abs_le.1 (wv_close H.mean (d1 hD) (d2 hD) s' z)
        have a2 := abs_le.1 (d2 hD s')
        have η0 := H.η0; have η1 : 0 ≤ 1 - η := by linarith [H.η1]
        rw [abs_le]
        constructor
        · linarith [mul_le_mul_of_nonneg_left a1.1 η0, mul_le_mul_of_nonneg_left a2.1 η1]
        · linarith [mul_le_mul_of_nonneg_left a1.2 η0, mul_le_mul_of_nonneg_left a2.2 η1]
    refine (mul_le_mul_of_nonneg_left k2 hβ).trans (mul_le_mul_of_nonneg_right ?_ hD0)
    linarith [H.β1]
  · refine le_trans ?_ hθ2
    rw [Real.dist_eq]
    show |J * _ - J * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hJ0]
    set X1 := after (lst R ζ J N e s b) κ u (pc K N e s b) with hX1
    set X2 := after (lst R ζ J N e' s b) κ u (pc K N e' s b) with hX2
    have hX : |X1 - X2| ≤ R.δ * W * (κ * ((1 + R.β) / 2 * D)) / 2 + R.δ * (D / J) :=
      after_close hκ.le rfl (hv s b) (lst_EQ_spread h2 s b) (lst_EQ_close hJ0 hD s b)
    have hX1m : 0 ≤ X1 ∧ X1 ≤ R.δ * N := after_mem fun l => lst_EQ_mem hN.le e s b l
    have hr := rp_close H.ℓ0 H.cdf (d1 hD) (d2 hD) s b
    have hr2 := rp_mem (ζ := ζ) e'.1 e'.2.1 s b
    have e1 : rp ζ e.1 e.2.1 s b * (1 + (1 - R.lam) * X1) - rp ζ e'.1 e'.2.1 s b * (1 + (1 - R.lam) * X2)
        = (rp ζ e.1 e.2.1 s b - rp ζ e'.1 e'.2.1 s b) * (1 + (1 - R.lam) * X1)
          + rp ζ e'.1 e'.2.1 s b * ((1 - R.lam) * (X1 - X2)) := by ring
    have hf : 0 ≤ 1 + (1 - R.lam) * X1 := by have := mul_nonneg hl hX1m.1; linarith
    have hf2 : 1 + (1 - R.lam) * X1 ≤ N := by
      have := mul_le_mul_of_nonneg_left hX1m.2 hl
      have := H.N_eq; linarith
    have k1 : |rp ζ e.1 e.2.1 s b * (1 + (1 - R.lam) * X1) - rp ζ e'.1 e'.2.1 s b * (1 + (1 - R.lam) * X2)|
        ≤ ℓ * (2 * D) * N + (1 - R.lam) * (R.δ * W * (κ * ((1 + R.β) / 2 * D)) / 2 + R.δ * (D / J)) := by
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hf]
        exact mul_le_mul hr hf2 hf (by positivity)
      · rw [abs_mul, abs_of_nonneg hr2.1, abs_mul, abs_of_nonneg hl]
        exact (mul_le_of_le_one_left (mul_nonneg hl (abs_nonneg _)) hr2.2).trans (mul_le_mul_of_nonneg_left hX hl)
    refine (mul_le_mul_of_nonneg_left k1 hJ0.le).trans ?_
    have hΛ : (1 - R.lam) * R.δ ≤ 1 := mul_le_one₀ H.lam1 hδ.le H.δ1
    have hΛ0 : 0 ≤ (1 - R.lam) * R.δ := mul_nonneg hl hδ.le
    -- both small terms together are at most `1 / (2 N)`
    have m1 : J * (2 * ℓ * N) + J * ((1 - R.lam) * R.δ * W * κ / 2) ≤ (1 - (1 - R.lam) * R.δ) / 2 := by
      have e2 : J * (2 * ℓ * N) + J * ((1 - R.lam) * R.δ * W * κ / 2)
          = (16 * (R.δ * ℓ * (m * T)) * N + (1 - R.lam) * R.δ * (12 * (R.δ * ℓ * (m * T)) * (κ * (m * T)) * N ^ 3))
            / (1 - R.β) := by
        rw [hJ, hK, hW]; field_simp; ring
      have e3 : 1 - (1 - R.lam) * R.δ = 1 / N := by
        rw [eq_div_iff hN.ne', mul_comm]; exact H.N_eq
      rw [e2, e3, div_le_iff₀ h1β, div_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have a1 : 0 ≤ 12 * (R.δ * ℓ * (m * T)) * (κ * (m * T)) * N ^ 3 := by positivity
      have a2 := mul_le_of_le_one_left a1 hΛ
      calc _ ≤ (16 * (R.δ * ℓ * (m * T)) * N + 12 * (R.δ * ℓ * (m * T)) * (κ * (m * T)) * N ^ 3) * (N * 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 32 * (R.δ * ℓ * (m * T)) * N ^ 2 + 24 * (R.δ * ℓ * (m * T)) * (κ * (m * T)) * N ^ 4 := by ring
        _ ≤ _ := n2
    have m2 : J * (ℓ * (2 * D) * N + (1 - R.lam) * (R.δ * W * (κ * ((1 + R.β) / 2 * D)) / 2 + R.δ * (D / J)))
        = (J * (2 * ℓ * N) + J * ((1 - R.lam) * R.δ * W * κ / 2) * ((1 + R.β) / 2) + (1 - R.lam) * R.δ) * D := by
      field_simp; ring
    rw [m2]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    have m3 : J * ((1 - R.lam) * R.δ * W * κ / 2) * ((1 + R.β) / 2) ≤ J * ((1 - R.lam) * R.δ * W * κ / 2) :=
      mul_le_of_le_one_right (by positivity) (by linarith [H.β1])
    linarith
  · refine le_trans ?_ hθ1
    rw [Real.dist_eq]
    show |K * _ - K * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hK0]
    have k1 := bidMap_close (E := lst R ζ J N e s b) (E' := lst R ζ J N e' s b) hκ.le (u := u) (p := pc K N e s b)
      (p' := pc K N e' s b) rfl rfl (k := k) rfl (hv s b) (lst_EQ_spread h2 s b) (lst_EQ_close hJ0 hD s b)
    refine (mul_le_mul_of_nonneg_left k1 hK0.le).trans ?_
    have k2 : K * (R.δ * W * (κ * ((1 + R.β) / 2 * D)) + R.δ * (D / J))
        = (6 * (R.δ * ℓ * (m * T)) * (κ * (m * T)) * N ^ 3 / (1 - R.β) * ((1 + R.β) / 2) + 1 / 4) * D := by
      rw [hJ, hW]; field_simp; rw [hK]; field_simp; ring
    rw [k2]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    have k3 : 6 * (R.δ * ℓ * (m * T)) * (κ * (m * T)) * N ^ 3 / (1 - R.β) ≤ 1 / 4 := by
      rw [div_le_iff₀ h1β]; linarith
    have k4 := mul_le_mul_of_nonneg_right k3 (show 0 ≤ (1 + R.β) / 2 by positivity)
    linarith

/-! ### Equilibria and fixed points -/

/-- Bond values that satisfy the lenders' condition lie between `0` and the value `N` of a safe bond. -/
lemma lender_bounds (H : TameL R η ζ u T N m ℓ) {V VR : S → ι → ℝ} {VD : S → ℝ} {Q : S → ι → ℝ}
    {P : S → ι → ι → ℝ}
    (hQ : ∀ s b, Q s b = rp ζ VR VD s b * (1 + (1 - R.lam) * after (R.stage V Q s b) κ u (P s b))) (s : S) (b : ι) :
    0 ≤ Q s b ∧ Q s b ≤ N := by
  have hl := H.lam0; have hδ := R.δ_pos
  have hN : 0 < N := one_pos.trans_le H.N1
  have hΛ : 0 < 1 - (1 - R.lam) * R.δ := by
    have := H.N_eq; by_contra hc
    have : N * (1 - (1 - R.lam) * R.δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (not_lt.1 hc)
    linarith
  obtain ⟨⟨s1, b1⟩, -, h1⟩ := exists_min_image (univ : Finset (S × ι)) (fun w => Q w.1 w.2) ⟨(s, b), mem_univ _⟩
  obtain ⟨⟨s2, b2⟩, -, h2⟩ := exists_max_image (univ : Finset (S × ι)) (fun w => Q w.1 w.2) ⟨(s, b), mem_univ _⟩
  simp only [mem_univ, true_implies, Prod.forall] at h1 h2
  have hA : ∀ s b, R.δ * Q s1 b1 ≤ after (R.stage V Q s b) κ u (P s b)
      ∧ after (R.stage V Q s b) κ u (P s b) ≤ R.δ * Q s2 b2 := fun s b => after_mem fun j => by
    have := mean_mem (R.pr_nonneg s) (R.pr_sum s) (f := fun s' => Q s' j) fun s' => ⟨h1 s' j, h2 s' j⟩
    exact ⟨mul_le_mul_of_nonneg_left this.1 hδ.le, mul_le_mul_of_nonneg_left this.2 hδ.le⟩
  have lo : 0 ≤ Q s1 b1 := by
    by_contra hc
    push Not at hc
    have e1 := hQ s1 b1
    have r1 := rp_mem (ζ := ζ) VR VD s1 b1
    have a1 := mul_le_mul_of_nonneg_left (hA s1 b1).1 hl
    set F := 1 + (1 - R.lam) * after (R.stage V Q s1 b1) κ u (P s1 b1) with hF
    have hF0 : F < 0 := by
      by_contra hF1
      have := mul_nonneg r1.1 (not_lt.1 hF1)
      linarith
    have e2 : F ≤ Q s1 b1 := by rw [e1]; nlinarith [r1.2]
    have : 0 < (1 - (1 - R.lam) * R.δ) * Q s1 b1 := by linarith
    have := mul_neg_of_pos_of_neg hΛ hc
    linarith
  have hi : Q s2 b2 ≤ N := by
    have e1 := hQ s2 b2
    have r1 := rp_mem (ζ := ζ) VR VD s2 b2
    have a1 := mul_le_mul_of_nonneg_left (hA s2 b2).2 hl
    have a2 := mul_nonneg hl ((mul_nonneg hδ.le lo).trans (hA s2 b2).1)
    set F := 1 + (1 - R.lam) * after (R.stage V Q s2 b2) κ u (P s2 b2) with hF
    have e2 : Q s2 b2 ≤ F := by rw [e1]; exact mul_le_of_le_one_left (by linarith) r1.2
    have e3 : (1 - (1 - R.lam) * R.δ) * Q s2 b2 ≤ (1 - (1 - R.lam) * R.δ) * N := by
      have := H.N_eq; linarith
    exact le_of_mul_le_mul_left e3 hΛ
  exact ⟨lo.trans (h1 s b), (h2 s b).trans hi⟩

/-- Zero-profit bids lie between `0` and `N`. -/
lemma bid_bounds (H : TameL R η ζ u T N m ℓ) {V Q : S → ι → ℝ} (hQ : ∀ s b, 0 ≤ Q s b ∧ Q s b ≤ N) (p : ι → ℝ)
    (s : S) (b k : ι) :
    0 ≤ (R.stage V Q s b).bidMap (logit κ) u p k ∧ (R.stage V Q s b).bidMap (logit κ) u p k ≤ N := by
  refine avg_mem ((R.stage V Q s b).prod_nonempty k) _ _
    (fun w _ => (R.stage V Q s b).weight_pos (logit_pos κ) u p w) fun w _ => ?_
  have h1 := mean_mem (R.pr_nonneg s) (R.pr_sum s) fun s' => hQ s' w.2
  exact ⟨mul_nonneg R.δ_pos.le h1.1, (mul_le_of_le_one_left h1.1 H.δ1).trans h1.2⟩

lemma lender_iff {V VR : S → ι → ℝ} {VD : S → ℝ} {Q : S → ι → ℝ} {P : S → ι → ι → ℝ} {π : S → ι → X → ι → ℝ}
    (hA : ∀ s b, IsEquilibrium (R.stage V Q s b) (logit κ) u (P s b) (π s b)) (s : S) (b : ι) :
    (Q s b = rp ζ VR VD s b * (1 + (1 - R.lam) *
      ∑ x, R.μ s x * ∑ j, π s b x j * (R.δ * (R.stage V Q s b).EQ j))) ↔
    Q s b = rp ζ VR VD s b * (1 + (1 - R.lam) * after (R.stage V Q s b) κ u (P s b)) := by
  have : ∑ x, R.μ s x * ∑ j, π s b x j * (R.δ * (R.stage V Q s b).EQ j) = after (R.stage V Q s b) κ u (P s b) := by
    unfold after
    refine sum_congr rfl fun x _ => ?_
    simp only [(hA s b).policy]; rfl
  rw [this]

/-- A fixed point of the joint map is an equilibrium. -/
lemma eq_of_fixed (H : TameL R η ζ u T N m ℓ) (hK0 : 0 < K) (hJ0 : 0 < J) {e : LV ι S}
    (he : LL R h η z ζ κ K J N u e = e) :
    R.RandomCostLong h η z ζ κ u e.1 e.2.1 (qc J N e) (pc K N e)
      (fun s b x j => logit κ ((lst R ζ J N e s b).val u (pc K N e s b) x) j)
      ∧ e.2.2.1 = (fun s b => J * qc J N e s b) ∧ e.2.2.2 = fun s b k => K * pc K N e s b k := by
  have hN : 0 < N := one_pos.trans_le H.N1
  have hQm : ∀ s b, 0 ≤ qc J N e s b ∧ qc J N e s b ≤ N := qc_mem hN.le e
  have q1 : ∀ s b, e.2.2.1 s b / J
      = rp ζ e.1 e.2.1 s b * (1 + (1 - R.lam) * after (lst R ζ J N e s b) κ u (pc K N e s b)) := fun s b => by
    have h3 := congrFun (congrFun (congrArg (fun w => w.2.2.1) he) s) b
    rw [← h3]; exact mul_div_cancel_left₀ _ hJ0.ne'
  have p1 : ∀ s b k, e.2.2.2 s b k / K = (lst R ζ J N e s b).bidMap (logit κ) u (pc K N e s b) k := fun s b k => by
    have h3 := congrFun (congrFun (congrFun (congrArg (fun w => w.2.2.2) he) s) b) k
    rw [← h3]; exact mul_div_cancel_left₀ _ hK0.ne'
  have q2 : ∀ s b, qc J N e s b = e.2.2.1 s b / J := fun s b => by
    have a1 : 0 ≤ after (lst R ζ J N e s b) κ u (pc K N e s b)
        ∧ after (lst R ζ J N e s b) κ u (pc K N e s b) ≤ R.δ * N := after_mem fun l => lst_EQ_mem hN.le e s b l
    have r1 := rp_mem (ζ := ζ) e.1 e.2.1 s b
    have a2 := mul_nonneg H.lam0 a1.1
    have a3 := mul_le_mul_of_nonneg_left a1.2 H.lam0
    have a4 := H.N_eq
    have b1 : 0 ≤ e.2.2.1 s b / J := by rw [q1]; exact mul_nonneg r1.1 (by linarith)
    have b2 : e.2.2.1 s b / J ≤ N := by
      rw [q1]; exact (mul_le_of_le_one_left (by linarith) r1.2).trans (by linarith)
    unfold qc; rw [min_eq_right b2, max_eq_right b1]
  have p2 : ∀ s b k, pc K N e s b k = e.2.2.2 s b k / K := fun s b k => by
    have b1 := bid_bounds (κ := κ) (V := wv ζ e.1 e.2.1) H hQm (pc K N e s b) s b k
    have b2 := p1 s b k
    change _ = (R.stage (wv ζ e.1 e.2.1) (qc J N e) s b).bidMap (logit κ) u (pc K N e s b) k at b2
    rw [← b2] at b1
    unfold pc; rw [min_eq_right b1.2, max_eq_right b1.1]
  have hA : ∀ s b, IsEquilibrium (R.stage (wv ζ e.1 e.2.1) (qc J N e) s b) (logit κ) u (pc K N e s b)
      (fun x j => logit κ ((lst R ζ J N e s b).val u (pc K N e s b) x) j) := fun s b =>
    ((lst R ζ J N e s b).isEquilibrium_iff (logit_pos κ) u _ _).2 ⟨by funext k; rw [p2 s b k]; exact p1 s b k, rfl⟩
  refine ⟨⟨hA, fun s b => ?_, fun s => ?_, fun s b => (lender_iff hA s b).2 ?_⟩, ?_, ?_⟩
  · exact (congrFun (congrFun (congrArg (fun w => w.1) he) s) b).symm
  · exact (congrFun (congrArg (fun w => w.2.1) he) s).symm
  · rw [q2 s b]; exact q1 s b
  · funext s b; rw [q2 s b, mul_div_cancel₀ _ hJ0.ne']
  · funext s b k; rw [p2 s b k, mul_div_cancel₀ _ hK0.ne']

/-- An equilibrium gives a fixed point. -/
lemma fixed_of_eq (H : TameL R η ζ u T N m ℓ) (hK0 : 0 < K) (hJ0 : 0 < J) {VR : S → ι → ℝ} {VD : S → ℝ}
    {Q : S → ι → ℝ} {P : S → ι → ι → ℝ} {π : S → ι → X → ι → ℝ} (he : R.RandomCostLong h η z ζ κ u VR VD Q P π) :
    LL R h η z ζ κ K J N u (VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k)
      = (VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k) ∧
    qc J N (VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k) = Q ∧
    pc K N (VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k) = P := by
  have hQ := fun s b => (lender_iff he.auction s b).1 (he.lender s b)
  have hQm := lender_bounds H hQ
  have hP : ∀ s b k, P s b k = (R.stage (wv ζ VR VD) Q s b).bidMap (logit κ) u (P s b) k := fun s b k =>
    congrFun (((R.stage (wv ζ VR VD) Q s b).isEquilibrium_iff (logit_pos κ) u _ _).1 (he.auction s b)).1 k
  have q2 : qc J N ((VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k) : LV ι S) = Q := by
    funext s b; unfold qc; simp only
    rw [mul_div_cancel_left₀ _ hJ0.ne', min_eq_right (hQm s b).2, max_eq_right (hQm s b).1]
  have p2 : pc K N ((VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k) : LV ι S) = P := by
    funext s b k; unfold pc; simp only
    have b1 := bid_bounds (κ := κ) (V := wv ζ VR VD) H hQm (P s b) s b k
    rw [← hP s b k] at b1
    rw [mul_div_cancel_left₀ _ hK0.ne', min_eq_right b1.2, max_eq_right b1.1]
  refine ⟨?_, q2, p2⟩
  unfold LL lst
  rw [q2, p2]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext s b; exact (he.repay s b).symm
  · funext s; exact (he.exclusion s).symm
  · funext s b; simp only; rw [← hQ s b]
  · funext s b k; simp only; rw [← hP s b k]

/-- **One Markov equilibrium in the infinite-horizon model with long-term debt.** Any finite set of
debt levels in `[0, T]`, any share `λ` of maturing debt with `δ (1 - λ) < 1`, any finite Markov chain
of public states, private spending, logit taste shocks of any scale, utility with slope at most `m`,
re-entry with any probability `η`. If the distribution function of the cost of default has slope at
most `ℓ` with `8 δ ℓ m T N⁴ (3 κ m T + 4) ≤ 1 - β`, `N = 1 / (1 - δ (1 - λ))`, there is exactly one
Markov equilibrium. -/
theorem long_debt_unique (H : TameL R η ζ u T N m ℓ) (hκ : 0 < κ)
    (hsmall : 8 * (R.δ * ℓ * (m * T)) * N ^ 4 * (3 * (κ * (m * T)) + 4) ≤ 1 - R.β) :
    ∃! e : (S → ι → ℝ) × (S → ℝ) × (S → ι → ℝ) × (S → ι → ι → ℝ) × (S → ι → X → ι → ℝ),
      R.RandomCostLong h η z ζ κ u e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hT := H.T_pos; have hm := H.m_pos; have hδ := R.δ_pos; have hℓ := H.ℓ0; have hl := H.lam0
  have hN : 0 < N := one_pos.trans_le H.N1
  have hΛ : (1 - R.lam) * R.δ < 1 := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.2 (not_lt.1 hc))
    linarith [H.N_eq]
  have hΛ0 : 0 ≤ (1 - R.lam) * R.δ := mul_nonneg hl hδ.le
  set K := 2 * (m * T) / (1 - R.β) with hK
  have hK0 : 0 < K := by positivity
  set J := 4 * K * R.δ with hJ
  have hJ0 : 0 < J := by positivity
  set σ := m * (3 * (N * T)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set W := ℓ * σ * N ^ 2 with hW
  have hWeq : ℓ * σ * N + (1 - R.lam) * R.δ * W = W := by
    have e1 : ℓ * σ * N = ℓ * σ * N * (N * (1 - (1 - R.lam) * R.δ)) := by rw [H.N_eq, mul_one]
    rw [hW]; linear_combination e1
  set A : Set (LV ι S) := {e | (∀ s i j, |e.1 s i - e.1 s j| ≤ σ) ∧ ∀ s i j, |qc J N e s i - qc J N e s j| ≤ W} with hA
  have hcl : IsClosed A := by
    have : A = (⋂ s, ⋂ i, ⋂ j, {e : LV ι S | |e.1 s i - e.1 s j| ≤ σ})
        ∩ ⋂ s, ⋂ i, ⋂ j, {e : LV ι S | |qc J N e s i - qc J N e s j| ≤ W} := by
      ext e; simp only [hA, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun s => isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_le (by fun_prop) continuous_const
    · refine isClosed_iInter fun s => isClosed_iInter fun i => isClosed_iInter fun j => ?_
      refine isClosed_le ?_ continuous_const
      unfold qc; fun_prop
  have hstep : ∀ e ∈ A, LL R h η z ζ κ K J N u e ∈ A := fun e he => by
    refine ⟨LL_spread H e, fun s i j => ?_⟩
    have h1 := LL_spreadQ (K := K) (κ := κ) H hσ0 he.1 he.2 s i j
    rw [hWeq] at h1
    refine (clipN_close _ _).trans (le_trans (le_of_eq ?_) h1)
    unfold LL; simp only
    rw [mul_div_cancel_left₀ _ hJ0.ne', mul_div_cancel_left₀ _ hJ0.ne']
  have : CompleteSpace A := hcl.completeSpace_coe
  have : Nonempty A := ⟨⟨0, fun s i j => by
    show |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero]; exact hσ0, fun s i j => by
    show |max 0 (min N ((0 : ℝ) / J)) - max 0 (min N ((0 : ℝ) / J))| ≤ _
    rw [sub_self, abs_zero]; positivity⟩⟩
  set f : A → A := fun e => ⟨LL R h η z ζ κ K J N u e.1, hstep e.1 e.2⟩ with hf
  have hcon : ContractingWith ⟨max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2),
      le_max_of_le_left (by linarith [H.β0])⟩ f := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => LL_close H hκ rfl rfl hsmall a.2.1 a.2.2⟩
    exact show max ((1 + R.β) / 2) ((1 + (1 - R.lam) * R.δ) / 2) < 1 from
      max_lt (by linarith [H.β1]) (by linarith)
  set w := hcon.fixedPoint f with hw
  have hw1 : LL R h η z ζ κ K J N u w.1 = w.1 := congrArg Subtype.val hcon.fixedPoint_isFixedPt
  obtain ⟨E1, E2, E3⟩ := eq_of_fixed H hK0 hJ0 hw1
  refine ⟨(w.1.1, w.1.2.1, qc J N w.1, pc K N w.1, _), E1, ?_⟩
  rintro ⟨VR, VD, Q, P, π⟩ he
  simp only at he
  obtain ⟨F1, F2, F3⟩ := fixed_of_eq (K := K) (J := J) H hK0 hJ0 he
  set e : LV ι S := (VR, VD, fun s b => J * Q s b, fun s b k => K * P s b k) with hedef
  have hVR : ∀ s i j, |e.1 s i - e.1 s j| ≤ σ := fun s i j => by
    rw [← F1]; exact LL_spread H e s i j
  -- the spread of the bond values is bounded by its own bound
  have hin : e ∈ A := by
    refine ⟨hVR, fun s i j => ?_⟩
    obtain ⟨⟨s0, i0, j0⟩, -, hmax⟩ := exists_max_image (univ : Finset (S × ι × ι))
      (fun w => |qc J N e w.1 w.2.1 - qc J N e w.1 w.2.2|) ⟨(s, i, j), mem_univ _⟩
    simp only [mem_univ, true_implies, Prod.forall] at hmax
    set G := |qc J N e s0 i0 - qc J N e s0 j0| with hG
    have h1 := LL_spreadQ (K := K) (κ := κ) H hσ0 hVR hmax s0 i0 j0
    have h2 : ∀ s b, rp ζ e.1 e.2.1 s b * (1 + (1 - R.lam) * after (lst R ζ J N e s b) κ u (pc K N e s b))
        = qc J N e s b := fun s b => by
      have h3 := congrFun (congrFun (congrArg (fun w => w.2.2.1) F1) s) b
      have h4 : J * (rp ζ e.1 e.2.1 s b * (1 + (1 - R.lam) * after (lst R ζ J N e s b) κ u (pc K N e s b)))
          = J * Q s b := h3
      rw [F2]; exact mul_left_cancel₀ hJ0.ne' h4
    rw [h2, h2] at h1
    have h5 : G ≤ W := by
      have h6 : (1 - (1 - R.lam) * R.δ) * G ≤ (1 - (1 - R.lam) * R.δ) * W := by linarith
      exact le_of_mul_le_mul_left h6 (by linarith)
    exact (hmax s i j).trans h5
  have hew : (⟨e, hin⟩ : A) = w := hcon.fixedPoint_unique (Subtype.ext F1)
  have hew' : e = w.1 := congrArg Subtype.val hew
  rw [← hew', F2, F3]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  funext s b x j
  have h1 : lst R ζ J N e s b = R.stage (wv ζ VR VD) Q s b := by unfold lst; rw [F2]
  have h2 := (he.auction s b).policy x j
  rw [← h1] at h2
  exact h2

end long

end OR02
