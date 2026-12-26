import OR02TwoPeriod
import OR01Main

/-!
# O-R02, logit shocks in the two-period economy

Theorem A of O-R01 survives endogenous default: with logit shocks every two-period economy has
exactly one equilibrium for small risk aversion, because the threshold does not depend on the
continuation value and the default rule does not depend on risk aversion.
-/

open Finset MeasureTheory

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

namespace TwoPeriod

variable (T : TwoPeriod ι X S)

/-- Exactly one equilibrium of O-R01 for all small `γ`, with the default rule of the economy. -/
theorem existsUnique_small [Nonempty ι] {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) {U : ℝ → ℝ → ℝ}
    {C : Set ℝ} (hU : LinearLimit U m C)
    (hC : ∀ p : ι → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) → ∀ x j,
      (T.auction (fun c => c) T.rule).cons p x j ∈ C) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃! e : (ι → ℝ) × (X → ι → ℝ),
      IsEquilibrium (T.auction (U γ) T.rule) (logit κ) (U γ) e.1 e.2 := by
  set E := T.auction (fun c => c) T.rule with hE
  have := E.nonempty_X
  obtain ⟨z, hz⟩ := Finite.exists_max fun z : X × X => |E.g z.1 - E.g z.2|
  set Γ := |E.g z.1 - E.g z.2| with hΓ
  have hδ : 0 < T.δ := T.δ_pos
  set A := κ * (4 + κ * m * Γ / 2) * T.δ / 4 * (E.size * Real.exp (κ * m * T.δ / 4 * E.size)) with hA
  have hA0 : 0 ≤ A := by have := E.size_nonneg; have := abs_nonneg (E.g z.1 - E.g z.2); positivity
  obtain ⟨ε, hε, h⟩ := hU (1 / (A + 1)) (by positivity)
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  refine Economy.existsUnique_explicit (E := T.auction (U γ) T.rule) (l := 0) (D := T.δ) hκ hm
    (by positivity) (h γ h0 h1) (fun x x' => hz (x, x')) (fun j => ?_) (fun p hp x j => ?_) ?_
  · have hq := T.EQ_mem (U γ) T.rule j
    exact ⟨mul_nonneg hδ.le hq.1, by rw [zero_add]; exact mul_le_of_le_one_right hδ.le hq.2⟩
  · refine hC p (fun k => ?_) x j
    have := hp k (Set.mem_univ k)
    rw [zero_add] at this
    exact this
  · have : κ * (1 / (A + 1)) * (4 + κ * m * Γ / 2) * T.δ / 4
        * (E.size * Real.exp (κ * m * T.δ / 4 * E.size)) = A / (A + 1) := by rw [hA]; ring
    refine lt_of_eq_of_lt this ?_
    rw [div_lt_one (by linarith)]; linarith

/-- Two equilibria of the two-period economy have the same choice probabilities and the same price
for every unit of debt that the grid allows. -/
def SameOutcome (M : Measure (ι → ℝ)) (q q' : Quotes L) (o o' : X → (ι → ℝ) → Outcome ι L) : Prop :=
  law M o = law M o' ∧
    (∀ i c c', (∃ j, i ≤ T.debt j) → q.bid.IsPriceAt i c → q'.bid.IsPriceAt i c' → c = c') ∧
    ∀ i c c', (∃ j, i ≤ -T.debt j) → q.ask.neg.IsPriceAt i c → q'.ask.neg.IsPriceAt i c' → c = c'

/-- From the auction on the grid to the two-period economy with endogenous default, for any shock
law without ties: if the auction with the default rule of the economy has exactly one equilibrium
for all small `γ`, then so has the whole economy. -/
theorem unique_of_grid [Nonempty ι] {M : Measure (ι → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {U : ℝ → ℝ → ℝ} {C : Set ℝ} (hU : LinearLimit U 1 C)
    (h1 : ∀ s, T.out s ∈ C) (h2 : ∀ s j, T.y2 s - T.debt j ∈ C)
    (htie : ∀ s j, T.debt j ≠ T.y2 s - T.out s)
    (hgrid : ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃! e : (ι → ℝ) × (X → ι → ℝ),
      IsEquilibrium (T.auction (U γ) T.rule) (choiceLaw M) (U γ) e.1 e.2) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      (∃ (d : S → ι → Bool) (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
        T.Equilibrium M (U γ) d q o) ∧
      ∀ (d d' : S → ι → Bool) (q q' : Quotes ι) (o o' : X → (ι → ℝ) → Outcome ι ι),
        T.Equilibrium M (U γ) d q o → T.Equilibrium M (U γ) d' q' o' →
          d = d' ∧ T.SameOutcome M q q' o o' := by
  classical
  obtain ⟨ε₁, hε₁, k₁⟩ := hgrid
  obtain ⟨ε₂, hε₂, k₂⟩ := hU (1 / 2) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun γ g0 g1 => ?_⟩
  have hN := k₂ γ g0 (g1.trans_le (min_le_right _ _))
  have hmono : StrictMonoOn (U γ) C := by
    intro c hc c' hc' hcc
    have := (abs_le.1 (hN c' hc' c hc)).1
    rw [abs_of_nonneg (sub_nonneg.2 hcc.le)] at this
    unfold Economy.bend at this
    nlinarith
  obtain ⟨⟨p, π⟩, hp, huniq⟩ := k₁ γ g0 (g1.trans_le (min_le_left _ _))
  have hopt := T.rule_optimal hmono.monotoneOn h1 h2
  constructor
  · obtain ⟨q, o, h3, -, -⟩ := grid_to_source hties hp (price_order_of_antitone hp
      (fun x j => by rw [hp.policy]; exact hpos _ _) (T.rule_antitone _))
    exact ⟨T.rule, q, o, hopt, h3⟩
  · intro d d' q q' o o' H H'
    have hd := T.optimal_unique hmono h1 h2 htie H.default
    have hd' := T.optimal_unique hmono h1 h2 htie H'.default
    subst hd
    refine ⟨hd'.symm, ?_⟩
    subst hd'
    obtain ⟨r, a1, a2, -⟩ := source_to_grid hties hpos H.auction
    obtain ⟨r', b1, b2, -⟩ := source_to_grid hties hpos H'.auction
    have e1 := huniq (r, law M o) a1
    have e2 := huniq (r', law M o') b1
    have e := e1.trans e2.symm
    have er : r = r' := congrArg Prod.fst e
    have el : law M o = law M o' := congrArg Prod.snd e
    subst er
    have hres : (T.auction (U γ) T.rule).resid = 0 := by
      show (1 - (1 : ℝ)) * T.due = 0; ring
    refine ⟨el, ?_, ?_⟩
    · rintro i c c' ⟨j, hj⟩ hc hc'
      have h0 : 0 < i := (Book.above_nonneg c).trans_lt hc.1
      obtain ⟨k, hk, m1, m2⟩ := unit_in_issue (T.auction (U γ) T.rule) h0 j
        (by rw [hres, sub_zero]; exact hj)
      rw [hc.unique ((a2 k i m1 m2).1 hk), hc'.unique ((b2 k i m1 m2).1 hk)]
    · rintro i c c' ⟨j, hj⟩ hc hc'
      have h0 : 0 < i := (Book.above_nonneg c).trans_lt hc.1
      obtain ⟨k, hk, m1, m2⟩ := unit_in_buyback (T.auction (U γ) T.rule) h0 j
        (by rw [hres, zero_sub]; exact hj)
      rw [hc.unique ((a2 k i m1 m2).2 hk), hc'.unique ((b2 k i m1 m2).2 hk)]

/-- **Uniqueness with endogenous default.** If the shocks have the logit choice law and no state
makes the government indifferent about default, then for all small `γ` the two-period economy has an
equilibrium, and all equilibria have the same default decision, the same choice probabilities and
the same price for every unit of debt. -/
theorem logit_unique [Nonempty ι] {M : Measure (ι → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hM : choiceLaw M = logit κ) {U : ℝ → ℝ → ℝ} {C : Set ℝ}
    (hU : LinearLimit U 1 C)
    (hC : ∀ p : ι → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) → ∀ x j,
      (T.auction (fun c => c) T.rule).cons p x j ∈ C)
    (h1 : ∀ s, T.out s ∈ C) (h2 : ∀ s j, T.y2 s - T.debt j ∈ C)
    (htie : ∀ s j, T.debt j ≠ T.y2 s - T.out s) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      (∃ (d : S → ι → Bool) (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
        T.Equilibrium M (U γ) d q o) ∧
      ∀ (d d' : S → ι → Bool) (q q' : Quotes ι) (o o' : X → (ι → ℝ) → Outcome ι ι),
        T.Equilibrium M (U γ) d q o → T.Equilibrium M (U γ) d' q' o' →
          d = d' ∧ T.SameOutcome M q q' o o' := by
  have hpos : ∀ v j, 0 < choiceLaw M v j := fun v j => by
    rw [hM]; unfold logit
    exact div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
  refine T.unique_of_grid hties hpos hU h1 h2 htie ?_
  rw [hM]
  exact T.existsUnique_small hκ zero_le_one hU hC

end TwoPeriod

end OR02
