import OR02Character
import OR02Mixed

/-!
# O-R02, an infinite-horizon economy with alternating market and settlement dates

Market dates `n = 0, 1, 2, …` alternate with settlement dates. At a market date the government has
no debt due and sells one-period debt from the grid. At the next settlement date income and the
consumption available after default are realised, the government repays or defaults, and it cannot
borrow. Then the next market date comes. Values, the default decision and bond prices are all
endogenous and the horizon is infinite. The link between cycles is the value `W (n + 1)` of the next
market date, which does not depend on what happens at the settlement date.

This is a special infinite-horizon economy: the debt limit is zero at settlement dates. The model
of the paper, with borrowing at every date, is not covered.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

namespace TwoPeriod

variable (T : TwoPeriod ι X S)

/-- The auction at a market date when the next market date is worth `w`. -/
noncomputable def market (u : ℝ → ℝ) (d : S → ι → Bool) (w : ℝ) : Economy ι X S :=
  { T.auction u d with V := fun s j => u (T.cons2 d s j) + T.β * w }

/-- Equilibrium of the infinite-horizon economy. `d n` is the default decision at the settlement
date after market date `n`, `q n` and `o n` are bids and decisions at market date `n`, `W n` is the
value of entering market date `n`. -/
structure Perpetual (M : Measure (ι → ℝ)) (u : ℝ → ℝ) (d : ℕ → S → ι → Bool) (q : ℕ → Quotes L)
    (o : ℕ → X → (ι → ℝ) → Outcome ι L) (W : ℕ → ℝ) : Prop where
  bounded : ∃ B, ∀ n, |W n| ≤ B
  /-- the government repays or defaults, whichever is worth more including the future -/
  default : ∀ n s j,
    (d n s j = true → u (T.out s) + T.β * W (n + 1) ≤ u (T.y2 s - T.debt j) + T.β * W (n + 1)) ∧
    (d n s j = false → u (T.y2 s - T.debt j) + T.β * W (n + 1) ≤ u (T.out s) + T.β * W (n + 1))
  auction : ∀ n, SourceEquilibrium (T.market u (d n) (W (n + 1))) M u (q n) (o n)
  /-- the Bellman equation -/
  value : ∀ n, W n = ∑ x, T.μ x *
    ∫ ε, payoff (T.market u (d n) (W (n + 1))) u (q n) x ε (o n x ε) ∂M

lemma market_EV (u : ℝ → ℝ) (d : S → ι → Bool) (w : ℝ) (j : ι) :
    (T.market u d w).EV j = (T.auction u d).EV j + T.β * w := by
  show ∑ s, T.pr s * (u (T.cons2 d s j) + T.β * w) = ∑ s, T.pr s * u (T.cons2 d s j) + T.β * w
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, T.pr_sum, one_mul]

lemma market_payoff (u : ℝ → ℝ) (d : S → ι → Bool) (w : ℝ) (q : Quotes L) (x : X) (ε : ι → ℝ)
    (o : Outcome ι L) : payoff (T.market u d w) u q x ε o
      = payoff (T.auction u d) u q x ε o + T.β ^ 2 * w := by
  unfold payoff
  rw [T.market_EV]
  show u (T.y1 - T.g x - T.due + cash q o) + T.β * ((T.auction u d).EV o.debt + T.β * w) + ε o.debt
    = u (T.y1 - T.g x - T.due + cash q o) + T.β * (T.auction u d).EV o.debt + ε o.debt + T.β ^ 2 * w
  ring

/-- A value that every debt level shares does not affect the auction. -/
lemma market_iff {M : Measure (ι → ℝ)} {u : ℝ → ℝ} {d : S → ι → Bool} {w : ℝ} {q : Quotes L}
    {o : X → (ι → ℝ) → Outcome ι L} :
    SourceEquilibrium (T.market u d w) M u q o ↔ SourceEquilibrium (T.auction u d) M u q o := by
  constructor
  · intro H
    exact ⟨H.covers_bid, H.covers_ask, H.measurable, H.clears, fun x ε o' ho' => by
      have := H.optimal x ε o' ho'
      rw [T.market_payoff, T.market_payoff] at this
      linarith, H.bid_profit, H.ask_profit⟩
  · intro H
    exact ⟨H.covers_bid, H.covers_ask, H.measurable, H.clears, fun x ε o' ho' => by
      rw [T.market_payoff, T.market_payoff]
      linarith [H.optimal x ε o' ho'], H.bid_profit, H.ask_profit⟩

end TwoPeriod

/-- The realised payoff is integrable when the shocks have a finite mean. -/
lemma payoff_integrable {E : Economy ι X S} {M : Measure (ι → ℝ)} [IsFiniteMeasure M] {u : ℝ → ℝ}
    {q : Quotes L} {o : X → (ι → ℝ) → Outcome ι L} (H : SourceEquilibrium E M u q o)
    (hM : ∀ j, Integrable (fun ε : ι → ℝ => ε j) M) (x : X) :
    Integrable (fun ε => payoff E u q x ε (o x ε)) M := by
  classical
  choose O hO hOd using exists_feasible H.covers_bid H.covers_ask
  set f : ι → ℝ := fun j => u (E.y - E.g x - E.b0 + cash q (O j)) + E.β * E.EV j with hf
  have e : (fun ε => payoff E u q x ε (o x ε))
      = fun ε => ∑ j, Set.indicator {ε | (o x ε).debt = j} (fun ε => f j + ε j) ε := by
    funext ε
    rw [sum_eq_single (o x ε).debt]
    · rw [Set.indicator_of_mem (by rfl)]
      unfold payoff
      rw [cash_unique (H.clears x ε) (hO _) (hOd _).symm]
    · intro j _ hj
      exact Set.indicator_of_notMem (fun h => hj (Set.mem_ofPred_eq ▸ h).symm) _
    · intro h; exact absurd (mem_univ _) h
  rw [e]
  exact integrable_finsetSum _ fun j _ =>
    ((integrable_const _).add (hM j)).indicator (H.measurable x j)

namespace TwoPeriod

variable {T : TwoPeriod ι X S}

/-- Every cycle of an infinite-horizon equilibrium is an equilibrium of the two-period economy. -/
theorem Perpetual.cycle {M : Measure (ι → ℝ)} {u : ℝ → ℝ} {d : ℕ → S → ι → Bool}
    {q : ℕ → Quotes L} {o : ℕ → X → (ι → ℝ) → Outcome ι L} {W : ℕ → ℝ}
    (H : T.Perpetual M u d q o W) (n : ℕ) : T.Equilibrium M u (d n) (q n) (o n) :=
  ⟨fun s j => ⟨fun h => by linarith [(H.default n s j).1 h],
    fun h => by linarith [(H.default n s j).2 h]⟩, T.market_iff.1 (H.auction n)⟩

/-- Value generated within one cycle. -/
noncomputable def cycleValue (T : TwoPeriod ι X S) (M : Measure (ι → ℝ)) (u : ℝ → ℝ)
    (d : S → ι → Bool) (q : Quotes L) (o : X → (ι → ℝ) → Outcome ι L) : ℝ :=
  ∑ x, T.μ x * ∫ ε, payoff (T.auction u d) u q x ε (o x ε) ∂M

lemma market_value {M : Measure (ι → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : ι → ℝ => ε j) M) {u : ℝ → ℝ} {d : S → ι → Bool} {q : Quotes L}
    {o : X → (ι → ℝ) → Outcome ι L} (H : SourceEquilibrium (T.auction u d) M u q o) (w : ℝ) :
    ∑ x, T.μ x * ∫ ε, payoff (T.market u d w) u q x ε (o x ε) ∂M
      = T.cycleValue M u d q o + T.β ^ 2 * w := by
  unfold cycleValue
  have : ∀ x, ∫ ε, payoff (T.market u d w) u q x ε (o x ε) ∂M
      = ∫ ε, payoff (T.auction u d) u q x ε (o x ε) ∂M + T.β ^ 2 * w := fun x => by
    simp only [T.market_payoff]
    rw [integral_add (payoff_integrable H hM x) (integrable_const _)]
    simp
  simp only [this, mul_add, sum_add_distrib]
  rw [← sum_mul, T.μ_sum, one_mul]

/-- **From cycles to the infinite horizon.** Any sequence of equilibria of the two-period economy
whose one-cycle values are bounded is an equilibrium of the infinite-horizon economy, for exactly
one sequence of values. -/
theorem perpetual_of_cycles {M : Measure (ι → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : ι → ℝ => ε j) M) (hβ : 0 ≤ T.β) (hβ1 : T.β < 1) {u : ℝ → ℝ}
    {d : ℕ → S → ι → Bool} {q : ℕ → Quotes L} {o : ℕ → X → (ι → ℝ) → Outcome ι L}
    (H : ∀ n, T.Equilibrium M u (d n) (q n) (o n)) {B : ℝ}
    (hB : ∀ n, |T.cycleValue M u (d n) (q n) (o n)| ≤ B) :
    ∃! W : ℕ → ℝ, T.Perpetual M u d q o W := by
  set r := T.β ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; nlinarith
  set R : ℕ → ℝ := fun n => T.cycleValue M u (d n) (q n) (o n) with hR
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hsum : ∀ n, Summable fun k => r ^ k * R (n + k) := fun n =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_right B) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 k)]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hr0 k)
  set W : ℕ → ℝ := fun n => ∑' k, r ^ k * R (n + k) with hW
  have hrec : ∀ n, W n = R n + r * W (n + 1) := fun n => by
    simp only [hW]
    rw [(hsum n).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, add_zero]
    congr 1
    refine tsum_congr fun k => ?_
    rw [pow_succ, show n + (k + 1) = n + 1 + k by ring]; ring
  have hWb : ∀ n, |W n| ≤ B / (1 - r) := fun n => by
    have h1 : ‖∑' k, r ^ k * R (n + k)‖ ≤ ∑' k, r ^ k * B :=
      tsum_of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_right B).hasSum fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 k)]
        exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hr0 k)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1] at h1
    calc |W n| ≤ (1 - r)⁻¹ * B := h1
      _ = B / (1 - r) := by rw [div_eq_inv_mul]
  refine ⟨W, ⟨⟨_, hWb⟩, fun n s j => ?_, fun n => T.market_iff.2 (H n).auction, fun n => ?_⟩, ?_⟩
  · exact ⟨fun h => by linarith [((H n).default s j).1 h],
      fun h => by linarith [((H n).default s j).2 h]⟩
  · rw [market_value hM (H n).auction]; exact hrec n
  · rintro W' H'
    obtain ⟨B', hB'⟩ := H'.bounded
    have hrec' : ∀ n, W' n = R n + r * W' (n + 1) := fun n => by
      rw [H'.value n, market_value hM (H n).auction]
    have hdiff : ∀ k n, |W' n - W n| ≤ r ^ k * (B' + B / (1 - r)) := by
      intro k
      induction k with
      | zero => intro n; rw [pow_zero, one_mul]
                exact (abs_sub _ _).trans (add_le_add (hB' n) (hWb n))
      | succ k ih =>
        intro n
        have : W' n - W n = r * (W' (n + 1) - W (n + 1)) := by rw [hrec' n, hrec n]; ring
        rw [this, abs_mul, abs_of_nonneg hr0, pow_succ]
        calc r * |W' (n + 1) - W (n + 1)| ≤ r * (r ^ k * (B' + B / (1 - r))) :=
              mul_le_mul_of_nonneg_left (ih _) hr0
          _ = _ := by ring
    funext n
    have hlim : Tendsto (fun k : ℕ => r ^ k * (B' + B / (1 - r))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (B' + B / (1 - r))
      rwa [zero_mul] at this
    have := ge_of_tendsto' hlim fun k => hdiff k n
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

/-- For all small CRRA coefficients any two equilibria of the infinite-horizon economy have, at every
date, the same default decision, choice probabilities and prices. -/
def PerpetuallyUnique (T : TwoPeriod ι X S) (M : Measure (ι → ℝ)) : Prop :=
  ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
    ∀ (d d' : ℕ → S → ι → Bool) (q q' : ℕ → Quotes ι) (o o' : ℕ → X → (ι → ℝ) → Outcome ι ι)
      (W W' : ℕ → ℝ), T.Perpetual M (crra γ) d q o W → T.Perpetual M (crra γ) d' q' o' W' →
        ∀ n, d n = d' n ∧ T.SameOutcome M (q n) (q' n) (o n) (o' n)

/-- Uniqueness in the two-period economy carries over to the infinite horizon. -/
theorem SmallRiskUnique.perpetual {M : Measure (ι → ℝ)} (h : SmallRiskUnique T M) :
    T.PerpetuallyUnique M := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun γ g0 g1 d d' q q' o o' W W' H H' n =>
    h γ g0 g1 _ _ _ _ _ _ (H.cycle n) (H'.cycle n)⟩

end TwoPeriod

open TwoPeriod

/-- **Self-fulfilling prices at any set of dates.** For shocks with a finite mean whose choice law is
exchangeable and not logit there is one infinite-horizon economy with alternating dates, endogenous
default and positive consumption such that, for every CRRA coefficient below some `ε > 0`, three
bid books `q 0`, `q 1`, `q 2` with different prices for the same units can follow each other in any
order: for every sequence `ℓ` there is an equilibrium in which the book at market date `n` is
`q (ℓ n)`. In particular there are three stationary equilibria and uncountably many equilibria. -/
theorem perpetual_multiplicity {M : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 3 → ℝ => ε j) M)
    (hties : NoTies M) (hP : ExchangeableNoise (arum M)) (hne : ¬ ∃ κ, 0 ≤ κ ∧ arum M = logit κ)
    {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) (hβ1 : β < 1) :
    ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.due = 0 ∧ 0 < T.debt 1 ∧
      T.Regular ∧ ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ∃ (q : Fin 3 → Quotes (Fin 3)) (o : Fin 3 → Unit → (Fin 3 → ℝ) → Outcome (Fin 3) (Fin 3)),
          (∀ i j, 0 < law M (o i) () j) ∧
          (∀ i i', i ≠ i' → ∀ t, 0 < t → t ≤ T.debt 1 → ∀ c c', (q i).bid.IsPriceAt t c →
            (q i').bid.IsPriceAt t c' → c ≠ c') ∧
          (∀ ℓ : ℕ → Fin 3, ∃ W, T.Perpetual M (crra γ) (fun _ => T.rule) (fun n => q (ℓ n))
            (fun n => o (ℓ n)) W) ∧
          ∀ i, ∃ w, T.Perpetual M (crra γ) (fun _ => T.rule) (fun _ => q i) (fun _ => o i)
            fun _ => w := by
  obtain ⟨T, h1, h2, h3, -, h4, h5, h6, h7, h8, ε, hε, h⟩ :=
    endogenous_multiplicity hties hP hne hβ hβδ
  refine ⟨T, h1, h2, h3, h4, ⟨h5, h6, h7, h8⟩, ε, hε, fun γ g0 g1 => ?_⟩
  obtain ⟨q, o, k1, k2, -, k4, -⟩ := (h γ g0 g1).1
  have hb0 : 0 ≤ T.β := by rw [h1]; exact hβ.le
  have hb1 : T.β < 1 := by rw [h1]; exact hβ1
  have key : ∀ ℓ : ℕ → Fin 3, ∃! W, T.Perpetual M (crra γ) (fun _ => T.rule) (fun n => q (ℓ n))
      (fun n => o (ℓ n)) W := fun ℓ => by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => |T.cycleValue M (crra γ) T.rule (q i) (o i)|
    exact perpetual_of_cycles hM hb0 hb1 (fun n => k1 (ℓ n)) fun n => hi (ℓ n)
  refine ⟨q, o, k2, k4, fun ℓ => (key ℓ).exists, fun i => ?_⟩
  -- a constant sequence of books has a constant value by uniqueness
  obtain ⟨W, hW, hu⟩ := key fun _ => i
  have hs : (fun n => W (n + 1)) = W := hu _ ⟨let ⟨B, hB⟩ := hW.bounded; ⟨B, fun n => hB _⟩,
    fun n => hW.default (n + 1), fun n => hW.auction (n + 1), fun n => hW.value (n + 1)⟩
  have hc : W = fun _ => W 0 := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih]; exact congrFun hs n
  exact ⟨W 0, hc ▸ hW⟩

/-- **Which independent shocks guarantee uniqueness, infinite horizon.** For independent shocks with
an atomless law of full support and finite mean, three debt levels and `0 < β < δ`, `β < 1`: small
risk aversion rules out multiple equilibria in every regular alternating economy exactly when the
choice law is logit. -/
theorem perpetual_characterisation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] [ν.IsOpenPosMeasure] (hν : Integrable (fun x : ℝ => x) ν) {β δ : ℝ}
    (hβ : 0 < β) (hβδ : β < δ) (hβ1 : β < 1) :
    (∀ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β → T.δ = δ → T.due = 0 → T.Regular →
        T.PerpetuallyUnique (iid ν)) ↔ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ := by
  have : IsProbabilityMeasure (iid ν) := by unfold iid; infer_instance
  have hties : NoTies (iid ν) := noTies_pi ν fun a => measure_singleton a
  have hM : ∀ j, Integrable (fun ε : Fin 3 → ℝ => ε j) (iid ν) := fun j =>
    (measurePreserving_eval (fun _ : Fin 3 => ν) j).integrable_comp_of_integrable hν
  constructor
  · intro h
    by_contra hne
    obtain ⟨T, h1, h2, h3, h0, h4, ε, hε, hT⟩ :=
      perpetual_multiplicity hM hties (iid_exchangeable ν) hne hβ hβδ hβ1
    obtain ⟨ε', hε', hu⟩ := h T h1 h2 h3 h4
    set γ := min ε ε' / 2 with hγ
    have hm : 0 < min ε ε' := lt_min hε hε'
    obtain ⟨q, o, -, k4, k5, -⟩ := hT γ (by positivity)
      (lt_of_lt_of_le (by linarith) (min_le_left _ _))
    obtain ⟨W, hW⟩ := k5 fun _ => 0
    obtain ⟨W', hW'⟩ := k5 fun _ => 1
    have hs := (hu γ (by positivity) (lt_of_lt_of_le (by linarith) (min_le_right _ _))
      _ _ _ _ _ _ _ _ hW hW' 0).2
    have hres : (T.auction (crra γ) T.rule).resid = 0 := by
      show (1 - (1 : ℝ)) * T.due = 0; ring
    obtain ⟨c, hc⟩ : ∃ c, (q 0).bid.IsPriceAt (T.debt 1) c := Book.exists_priceAt h0 (by
      have := (hW.cycle 0).auction.covers_bid 1
      rw [hres, sub_zero] at this
      exact this)
    obtain ⟨c', hc'⟩ : ∃ c, (q 1).bid.IsPriceAt (T.debt 1) c := Book.exists_priceAt h0 (by
      have := (hW'.cycle 0).auction.covers_bid 1
      rw [hres, sub_zero] at this
      exact this)
    exact k4 0 1 (by decide) _ h0 le_rfl c c' hc hc' (hs.2.1 _ c c' ⟨1, le_rfl⟩ hc hc')
  · rintro ⟨κ, hκ, hM'⟩ T _ _ _ hT
    exact SmallRiskUnique.perpetual (logit_crra hT hties hκ hM').1

end OR02
