import Witness
import OR02Mixed
open MeasureTheory ProbabilityTheory OR01 OR02

theorem priced_three {T : TwoPeriod (Fin 3) Unit (Fin 3)} {M : Measure (Fin 3 → ℝ)}
    {u : ℝ → ℝ} (h : ThreeAuctionEquilibria T M u T.rule) (ht : 0 < T.debt 1) :
    Priced (n := 0) T M u := by
  apply priced_of_three
  obtain ⟨q, o, eq, pos, _, prices, _⟩ := h
  refine ⟨q, o, eq, ?_, T.debt 1, ht, ⟨1, le_rfl⟩, prices⟩
  intro i x j
  cases x
  exact pos i j

theorem typed_priced {κ c β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) (hκ : 0 < κ) (hc : 0 < c) :
    ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.Regular ∧
      0 < T.debt 1 ∧ SmallRiskUnique T (Measure.pi fun _ : Fin 3 => gumbel κ) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → Priced (n := 0) T (typedShock κ c) (crra γ) ∧
        Priced (n := 0) T (typedShock κ c) (cara γ) := by
  have := typedShock_prob κ c
  obtain ⟨T, hb, hd, _, _, hp, ho, hr, hn, ht, ε, hε, h⟩ :=
    endogenous_multiplicity (typedShock_noTies hκ c) (typed_exchangeable hκ c)
      (typed_not_logit hκ hc) hβ hβδ
  have hT : T.Regular := ⟨ho, hr, hn, ht⟩
  exact ⟨T, hb, hd, hT, hp, (gumbel_crra hT hκ).1, ε, hε, fun γ i j =>
    ⟨priced_three (h γ i j).1 hp, priced_three (h γ i j).2 hp⟩⟩
#print axioms typed_priced
