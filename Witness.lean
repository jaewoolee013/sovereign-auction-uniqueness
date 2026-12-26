import OR02Levels
import OR01Gauss

open Finset MeasureTheory ProbabilityTheory OR01 OR02

/- A direct price witness for the user's question.
The price is actually quoted at a positive traded quantity, and each pair differs. -/
def Priced {n : ℕ} (T : TwoPeriod (Fin (n + 3)) Unit (Fin 3))
    (M : Measure (Fin (n + 3) → ℝ)) (u : ℝ → ℝ) : Prop :=
  ∃ (q : Fin 3 → Quotes (Fin (n + 3)))
    (o : Fin 3 → Unit → (Fin (n + 3) → ℝ) → Outcome (Fin (n + 3)) (Fin (n + 3)))
    (t : ℝ) (j : Fin (n + 3)) (price : Fin 3 → ℝ),
    0 < t ∧ t ≤ T.debt j ∧ Function.Injective price ∧
    ∀ i, T.Equilibrium M u T.rule (q i) (o i) ∧
      0 < law M (o i) () j ∧ (q i).bid.IsPriceAt t (price i)

theorem priced_of_three {n : ℕ} {T : TwoPeriod (Fin (n + 3)) Unit (Fin 3)}
    {M : Measure (Fin (n + 3) → ℝ)} {u : ℝ → ℝ}
    (h : ThreeOutcomes T M u) : Priced T M u := by
  obtain ⟨q, o, heq, hpos, t, ht, ⟨j, hj⟩, hd⟩ := h
  have hz : (T.auction u T.rule).resid = 0 := by
    show (1 - (1 : ℝ)) * T.due = 0
    ring
  have hex : ∀ i, ∃ c, (q i).bid.IsPriceAt t c := fun i => by
    refine Book.exists_priceAt ht ?_
    have hcover := (heq i).auction.covers_bid j
    rw [hz, sub_zero] at hcover
    exact hj.trans hcover
  choose price hp using hex
  refine ⟨q, o, t, j, price, ht, hj, ?_, fun i => ⟨heq i, hpos i () j, hp i⟩⟩
  intro i k e
  by_contra hne
  exact hd i k hne t ht le_rfl _ _ (hp i) (hp k) e

theorem normal_priced (n : ℕ) (m : ℝ) {v : NNReal} (hv : v ≠ 0) {β δ : ℝ}
    (hβ : 0 < β) (hβδ : β < δ) :
    ∃ T : TwoPeriod (Fin (n + 3)) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.due = 0 ∧
    T.Regular ∧ ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      Priced T (Measure.pi fun _ : Fin (n+3) => gaussianReal m v) (crra γ) ∧
      Priced T (Measure.pi fun _ : Fin (n+3) => gaussianReal m v) (cara γ) := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have : (gaussianReal m v).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure
  obtain ⟨T, hb, hd, h0, hr, ε, hε, hh⟩ :=
    levels_multiplicity n (gaussianReal m v)
      (lightTail_not_logit _ fun a => integrable_exp_mul_gaussianReal a) hβ hβδ
  exact ⟨T, hb, hd, h0, hr, ε, hε, fun γ h1 h2 =>
    ⟨priced_of_three (hh γ h1 h2).1, priced_of_three (hh γ h1 h2).2⟩⟩

#print axioms normal_priced
