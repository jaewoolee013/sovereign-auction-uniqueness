import OR02Order
import OR01Family

/-!
# O-R02, a two-period economy with an explicit default decision

Period 1: the auction. Period 2: income and the consumption available after default are realised
and the government repays its one-period debt or defaults, whichever gives more utility. The value
of the government and the payoff of a bond are computed from this decision; they are not data.
-/

open Finset MeasureTheory

namespace OR02

open OR01

/-- Primitives of the two-period economy. None of them depends on the utility function. -/
structure TwoPeriod (ι X S : Type*) [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] where
  /-- grid for the debt that is due in period 2 -/
  debt : ι → ℝ
  debt_mono : StrictMono debt
  /-- debt due in period 1; it matures completely -/
  due : ℝ
  y1 : ℝ
  g : X → ℝ
  μ : X → ℝ
  μ_pos : ∀ x, 0 < μ x
  μ_sum : ∑ x, μ x = 1
  /-- income in period 2 -/
  y2 : S → ℝ
  /-- consumption in period 2 after default -/
  out : S → ℝ
  pr : S → ℝ
  pr_nonneg : ∀ s, 0 ≤ pr s
  pr_sum : ∑ s, pr s = 1
  β : ℝ
  δ : ℝ
  δ_pos : 0 < δ

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

namespace TwoPeriod

variable (T : TwoPeriod ι X S)

/-- Consumption in period 2 when the default decision is `d` (`true` means repay). -/
def cons2 (d : S → ι → Bool) (s : S) (j : ι) : ℝ := if d s j then T.y2 s - T.debt j else T.out s

/-- The default decision `d` is optimal in period 2, in every state and at every debt level. -/
def Optimal (u : ℝ → ℝ) (d : S → ι → Bool) : Prop :=
  ∀ s j, (d s j = true → u (T.out s) ≤ u (T.y2 s - T.debt j)) ∧
    (d s j = false → u (T.y2 s - T.debt j) ≤ u (T.out s))

/-- The auction of period 1. The continuation value is the utility that the decision `d` gives in
period 2, a bond pays one if `d` is to repay and nothing otherwise. -/
noncomputable def auction (u : ℝ → ℝ) (d : S → ι → Bool) : Economy ι X S where
  debt := T.debt
  debt_mono := T.debt_mono
  b0 := T.due
  lam := 1
  y := T.y1
  g := T.g
  μ := T.μ
  μ_pos := T.μ_pos
  μ_sum := T.μ_sum
  β := T.β
  δ := T.δ
  δ_pos := T.δ_pos
  prS := T.pr
  prS_nonneg := T.pr_nonneg
  prS_sum := T.pr_sum
  V := fun s j => u (T.cons2 d s j)
  Q := fun s j => if d s j then 1 else 0

/-- An equilibrium of the two-period economy: the default decision is optimal in period 2 and the
auction of period 1 is in equilibrium given what follows from it. -/
structure Equilibrium (M : Measure (ι → ℝ)) (u : ℝ → ℝ) (d : S → ι → Bool) (q : Quotes L)
    (o : X → (ι → ℝ) → Outcome ι L) : Prop where
  default : T.Optimal u d
  auction : SourceEquilibrium (T.auction u d) M u q o

/-- The value in period 2 is the better of repaying and defaulting. -/
lemma value_eq_max {u : ℝ → ℝ} {d : S → ι → Bool} (h : T.Optimal u d) (s : S) (j : ι) :
    (T.auction u d).V s j = max (u (T.y2 s - T.debt j)) (u (T.out s)) := by
  show u (T.cons2 d s j) = _
  unfold cons2
  by_cases hd : d s j = true
  · rw [ite_eq_left hd, max_eq_left ((h s j).1 hd)]
  · rw [ite_eq_right hd, max_eq_right ((h s j).2 (by simpa using hd))]

/-- The expected payoff of a bond is the probability of repayment. -/
lemma EQ_eq (u : ℝ → ℝ) (d : S → ι → Bool) (j : ι) :
    (T.auction u d).EQ j = ∑ s ∈ univ.filter (fun s => d s j = true), T.pr s := by
  show ∑ s, T.pr s * (if d s j then (1 : ℝ) else 0) = _
  rw [sum_filter]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

lemma EQ_mem (u : ℝ → ℝ) (d : S → ι → Bool) (j : ι) :
    0 ≤ (T.auction u d).EQ j ∧ (T.auction u d).EQ j ≤ 1 := by
  rw [T.EQ_eq]
  refine ⟨sum_nonneg fun s _ => T.pr_nonneg s, ?_⟩
  rw [← T.pr_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => T.pr_nonneg s

/-- The efficient rule: repay exactly when debt is at most `y2 - out`. -/
noncomputable def rule (s : S) (j : ι) : Bool := decide (T.debt j ≤ T.y2 s - T.out s)

/-- The rule is optimal for every increasing utility function, so the default decision and the bond
payoff do not depend on risk aversion. -/
lemma rule_optimal {u : ℝ → ℝ} {C : Set ℝ} (hu : MonotoneOn u C) (h1 : ∀ s, T.out s ∈ C)
    (h2 : ∀ s j, T.y2 s - T.debt j ∈ C) : T.Optimal u T.rule := by
  intro s j
  unfold rule
  constructor
  · intro h
    exact hu (h1 s) (h2 s j) (by linarith [of_decide_eq_true h])
  · intro h
    exact hu (h2 s j) (h1 s) (by linarith [not_le.1 (of_decide_eq_false h)])

/-- Off ties every optimal decision under a strictly increasing utility function is the rule. -/
lemma optimal_unique {u : ℝ → ℝ} {C : Set ℝ} (hu : StrictMonoOn u C) (h1 : ∀ s, T.out s ∈ C)
    (h2 : ∀ s j, T.y2 s - T.debt j ∈ C) (htie : ∀ s j, T.debt j ≠ T.y2 s - T.out s)
    {d : S → ι → Bool} (hd : T.Optimal u d) : d = T.rule := by
  funext s j
  unfold rule
  rcases lt_or_gt_of_ne (htie s j) with h | h
  · rw [decide_eq_true h.le]
    by_contra hne
    have := (hd s j).2 (by simpa using hne)
    exact absurd (hu (h1 s) (h2 s j) (by linarith)) (not_lt.2 this)
  · rw [decide_eq_false (not_le.2 h)]
    by_contra hne
    have := (hd s j).1 (by simpa using hne)
    exact absurd (hu (h2 s j) (h1 s) (by linarith)) (not_lt.2 this)

lemma rule_antitone (u : ℝ → ℝ) : Antitone (T.auction u T.rule).EQ := by
  intro i j hij
  rw [T.EQ_eq, T.EQ_eq]
  refine sum_le_sum_of_subset_of_nonneg (fun s => ?_) fun s _ _ => T.pr_nonneg s
  simp only [mem_filter, mem_univ, true_and, rule, decide_eq_true_eq]
  exact (T.debt_mono.monotone hij).trans

end TwoPeriod

/-- Parameters that put two prescribed points of the choice problem inside a two-period economy.
`h1`, `h2` are repayment probabilities, `τ1`, `τ2` locate the default thresholds. -/
lemma exists_params {β δ t1 t2 D r1 r2 : ℝ} (hβ : 0 < β) (hβδ : β < δ) (ht : t1 < t2) (h0 : 0 < r1)
    (hr : r1 < r2) (h1 : r2 < 1) :
    ∃ a b k1 k2 n1 n2 τ1 τ2 : ℝ, r1 < a ∧ a < b ∧ b < r2 ∧ 0 < k2 ∧ k2 < k1 ∧ k1 < 1 ∧ 0 < n1 ∧
      0 < n2 ∧ 0 < τ1 ∧ τ1 < n1 ∧ 0 < τ2 ∧ τ2 < n2 ∧
      δ * (k2 + (k1 - k2) * a) * n1 - β * (k1 * n1 + (1 - k1) * τ1) = t1 ∧
      δ * (k2 + (k1 - k2) * b) * n1 - β * (k1 * n1 + (1 - k1) * τ1) = t2 ∧
      δ * k2 * n2 - β * (k2 * n2 + (k1 - k2) * τ2) = D := by
  have hδ : 0 < δ := hβ.trans hβδ
  obtain ⟨a, ha⟩ : ∃ a, a = (r1 + r2) / 2 := ⟨_, rfl⟩
  have ha1 : r1 < a := by rw [ha]; linarith
  have ha2 : a < r2 := by rw [ha]; linarith
  have ha0 : 0 < a := h0.trans ha1
  obtain ⟨r, hrdef⟩ : ∃ r, r = β / δ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hr1 : r < 1 := by rw [hrdef, div_lt_one hδ]; exact hβδ
  have hrδ : δ * r = β := by rw [hrdef]; field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = r * (1 - a * (1 - r)) := ⟨_, rfl⟩
  have har : 0 < a * (1 - r) := mul_pos ha0 (by linarith)
  have har1 : a * (1 - r) < 1 := by nlinarith
  have hθ0 : 0 < θ := by rw [hθ]; exact mul_pos hr0 (by linarith)
  have hθr : θ < r := by rw [hθ]; nlinarith
  have hθ1 : θ < 1 := hθr.trans hr1
  obtain ⟨c, hc⟩ : ∃ c, c = δ * (θ + (1 - θ) * a) - β := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have : c = δ * (a * (1 - r) * (1 - r * (1 - a))) := by rw [hc, ← hrδ, hθ]; ring
    rw [this]
    have : r * (1 - a) < 1 := by nlinarith
    exact mul_pos hδ (mul_pos har (by linarith))
  obtain ⟨K, hK⟩ : ∃ K, K = δ * (1 - θ) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact mul_pos hδ (by linarith)
  obtain ⟨η, hη⟩ : ∃ η, η = min ((r2 - a) / 2) ((t2 - t1) * c / (K * (|t1| + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by linarith) (div_pos (mul_pos (by linarith) hc0)
      (mul_pos hK0 (by linarith [abs_nonneg t1])))
  have hη1 : η ≤ (r2 - a) / 2 := by rw [hη]; exact min_le_left _ _
  have hη2 : η * (K * (|t1| + 1)) ≤ (t2 - t1) * c := by
    rw [← le_div_iff₀ (mul_pos hK0 (by linarith [abs_nonneg t1])), hη]; exact min_le_right _ _
  obtain ⟨N, hN⟩ : ∃ N, N = (t2 - t1) / (K * η) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact div_pos (by linarith) (mul_pos hK0 hη0)
  have hNη : K * η * N = t2 - t1 := by rw [hN]; field_simp
  have hNc : |t1| + 1 ≤ N * c := by
    have : (|t1| + 1) * (K * η) ≤ N * c * (K * η) := by
      calc (|t1| + 1) * (K * η) = η * (K * (|t1| + 1)) := by ring
        _ ≤ (t2 - t1) * c := hη2
        _ = N * c * (K * η) := by rw [← hNη]; ring
    exact le_of_mul_le_mul_right this (mul_pos hK0 hη0)
  obtain ⟨m, hm⟩ : ∃ m, m = N * c - t1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; linarith [le_abs_self t1]
  obtain ⟨k1, hk⟩ : ∃ k1, k1 = min (1 / 2) (N * β / (4 * m)) := ⟨_, rfl⟩
  have hk0 : 0 < k1 := by rw [hk]; exact lt_min (by norm_num) (by positivity)
  have hk2 : k1 ≤ 1 / 2 := by rw [hk]; exact min_le_left _ _
  have hk3 : k1 * (4 * m) ≤ N * β := by
    rw [← le_div_iff₀ (by positivity), hk]; exact min_le_right _ _
  have hNβ : 0 < N * β := mul_pos hN0 hβ
  have h1k : 0 < 1 - k1 := by linarith
  have hk2lt : θ * k1 < k1 := by nlinarith
  have hA : 0 < (δ - β) * (θ * k1) := mul_pos (by linarith) (mul_pos hθ0 hk0)
  have hB : 0 < β * k1 - δ * (θ * k1) := by
    have : β * k1 - δ * (θ * k1) = k1 * (δ * (r - θ)) := by rw [← hrδ]; ring
    rw [this]; exact mul_pos hk0 (mul_pos hδ (by linarith))
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = |D| / ((δ - β) * (θ * k1)) + |D| / (β * k1 - δ * (θ * k1)) + 1 :=
    ⟨_, rfl⟩
  have hn20 : 0 < n2 := by
    rw [hn2]
    have := div_nonneg (abs_nonneg D) hA.le
    have := div_nonneg (abs_nonneg D) hB.le
    linarith
  have hD1 : D < (δ - β) * (θ * k1) * n2 := by
    have e : |D| = (δ - β) * (θ * k1) * (|D| / ((δ - β) * (θ * k1))) := (mul_div_cancel₀ _ hA.ne').symm
    have : |D| / ((δ - β) * (θ * k1)) < n2 := by
      rw [hn2]; linarith [div_nonneg (abs_nonneg D) hB.le]
    have := mul_lt_mul_of_pos_left this hA
    rw [← e] at this
    linarith [le_abs_self D]
  have hD2 : -((β * k1 - δ * (θ * k1)) * n2) < D := by
    have e : |D| = (β * k1 - δ * (θ * k1)) * (|D| / (β * k1 - δ * (θ * k1))) :=
      (mul_div_cancel₀ _ hB.ne').symm
    have : |D| / (β * k1 - δ * (θ * k1)) < n2 := by
      rw [hn2]; linarith [div_nonneg (abs_nonneg D) hA.le]
    have := mul_lt_mul_of_pos_left this hB
    rw [← e] at this
    linarith [neg_abs_le D]
  have hβk : 0 < β * (k1 - θ * k1) := mul_pos hβ (by linarith)
  have hβk1 : 0 < β * (1 - k1) := mul_pos hβ h1k
  refine ⟨a, a + η, k1, θ * k1, N / k1, n2, m / (β * (1 - k1)),
    ((δ - β) * (θ * k1) * n2 - D) / (β * (k1 - θ * k1)), ha1, by linarith, by linarith,
    mul_pos hθ0 hk0, hk2lt, by linarith, by positivity, hn20, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hβk1 hk0]
    nlinarith
  · exact div_pos (by linarith) hβk
  · rw [div_lt_iff₀ hβk]
    nlinarith
  · have e1 : β * ((1 - k1) * (m / (β * (1 - k1)))) = m := by field_simp
    have e2 : δ * (θ * k1 + (k1 - θ * k1) * a) * (N / k1) = δ * (θ + (1 - θ) * a) * N := by
      field_simp
    have e3 : β * (k1 * (N / k1)) = β * N := by field_simp
    rw [mul_add β, e1, e2, e3, hm, hc]; ring
  · have e1 : β * ((1 - k1) * (m / (β * (1 - k1)))) = m := by field_simp
    have e2 : δ * (θ * k1 + (k1 - θ * k1) * (a + η)) * (N / k1)
        = δ * (θ + (1 - θ) * a) * N + δ * (1 - θ) * η * N := by field_simp; ring
    have e3 : β * (k1 * (N / k1)) = β * N := by field_simp
    rw [mul_add β, e1, e2, e3, ← hK, hNη, hm, hc]; ring
  · have e1 : β * ((k1 - θ * k1) * (((δ - β) * (θ * k1) * n2 - D) / (β * (k1 - θ * k1))))
        = (δ - β) * (θ * k1) * n2 - D := by
      rw [← mul_assoc, mul_div_cancel₀ _ hβk.ne']
    rw [mul_add β, e1]; ring

end OR02
