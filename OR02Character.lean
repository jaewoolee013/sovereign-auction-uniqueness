import OR02Endogenous
import OR02Logit
import OR02Gumbel
import OR01Gauss

/-!
# O-R02, which shocks make small risk aversion safe?

In two-period economies with endogenous default and one-period debt, small risk aversion restores
uniqueness of the auction equilibrium in every economy exactly when choice probabilities are logit.
Normal shocks fail, Gumbel shocks work.
-/

open Finset MeasureTheory ProbabilityTheory

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

/-- Consumption is positive in both periods, whatever investors bid between zero and `δ` and
whatever the government does, and the default decision is never a tie. -/
structure TwoPeriod.Regular (T : TwoPeriod ι X S) : Prop where
  out_pos : ∀ s, 0 < T.out s
  repay_pos : ∀ s j, 0 < T.y2 s - T.debt j
  no_tie : ∀ s j, T.debt j ≠ T.y2 s - T.out s
  cons_pos : ∀ p : ι → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) → ∀ x j,
    0 < (T.auction (fun c => c) T.rule).cons p x j

/-- A finite union of bounded ranges of positive consumption lies in an interval `[a, b]`, `a > 0`. -/
lemma TwoPeriod.Regular.exists_interval {T : TwoPeriod ι X S} (h : T.Regular) :
    ∃ a b, 0 < a ∧ (∀ s, T.out s ∈ Set.Icc a b) ∧ (∀ s j, T.y2 s - T.debt j ∈ Set.Icc a b) ∧
      ∀ p : ι → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) → ∀ x j,
        (T.auction (fun c => c) T.rule).cons p x j ∈ Set.Icc a b := by
  set E := T.auction (fun c => c) T.rule with hE
  set K : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 T.δ with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKn : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, T.δ_pos.le⟩⟩
  have hmem : ∀ p : ι → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) ↔ p ∈ K := fun p => by
    simp only [hK, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  have hcont : ∀ z : X × ι, Continuous fun p : ι → ℝ => E.cons p z.1 z.2 := fun z =>
    continuous_const.add (E.continuous_revenue z.2)
  -- one interval for every item of a finite list
  have h1 : ∀ z : (X × ι) ⊕ (S ⊕ (S × ι)), ∃ a b, 0 < a ∧ (match z with
      | Sum.inl z => ∀ p ∈ K, E.cons p z.1 z.2 ∈ Set.Icc a b
      | Sum.inr (Sum.inl s) => T.out s ∈ Set.Icc a b
      | Sum.inr (Sum.inr z) => T.y2 z.1 - T.debt z.2 ∈ Set.Icc a b) := by
    rintro (z | s | z)
    · obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn hKn (hcont z).continuousOn
      obtain ⟨p', hp', hmax⟩ := hKc.exists_isMaxOn hKn (hcont z).continuousOn
      exact ⟨E.cons p z.1 z.2, E.cons p' z.1 z.2, h.cons_pos p ((hmem p).2 hp) _ _,
        fun r hr => ⟨hmin hr, hmax hr⟩⟩
    · exact ⟨T.out s, T.out s, h.out_pos s, le_rfl, le_rfl⟩
    · exact ⟨_, _, h.repay_pos z.1 z.2, le_rfl, le_rfl⟩
  choose A B hA hAB using h1
  rcases isEmpty_or_nonempty ((X × ι) ⊕ (S ⊕ (S × ι))) with he | hne
  · refine ⟨1, 1, one_pos, fun s => (he.false (Sum.inr (Sum.inl s))).elim,
      fun s j => (he.false (Sum.inr (Sum.inr (s, j)))).elim,
      fun p _ x j => (he.false (Sum.inl (x, j))).elim⟩
  obtain ⟨zA, hzA⟩ := Finite.exists_min A
  obtain ⟨zB, hzB⟩ := Finite.exists_max B
  have hsub : ∀ z, Set.Icc (A z) (B z) ⊆ Set.Icc (A zA) (B zB) := fun z =>
    Set.Icc_subset_Icc (hzA z) (hzB z)
  exact ⟨A zA, B zB, hA zA, fun s => hsub _ (hAB (Sum.inr (Sum.inl s))),
    fun s j => hsub _ (hAB (Sum.inr (Sum.inr (s, j)))),
    fun p hp x j => hsub _ (hAB (Sum.inl (x, j)) p ((hmem p).1 hp))⟩

/-- For all small CRRA coefficients all equilibria of `T` have the same default decision, the same
choice probabilities and the same prices. -/
def SmallRiskUnique (T : TwoPeriod ι X S) (M : Measure (ι → ℝ)) : Prop :=
  ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
    ∀ (d d' : S → ι → Bool) (q q' : Quotes ι) (o o' : X → (ι → ℝ) → Outcome ι ι),
      T.Equilibrium M (crra γ) d q o → T.Equilibrium M (crra γ) d' q' o' →
        d = d' ∧ T.SameOutcome M q q' o o'

/-- **Logit shocks, CRRA utility, endogenous default.** An equilibrium exists and is unique for all
small coefficients of risk aversion. -/
theorem logit_crra [Nonempty ι] {T : TwoPeriod ι X S} (hT : T.Regular) {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) {κ : ℝ} (hκ : 0 ≤ κ) (hM : choiceLaw M = logit κ) :
    SmallRiskUnique T M ∧ ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃ (d : S → ι → Bool) (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
        T.Equilibrium M (crra γ) d q o := by
  obtain ⟨a, b, ha, h1, h2, h3⟩ := hT.exists_interval
  obtain ⟨ε, hε, h⟩ := T.logit_unique hties hκ hM (crra_linearLimit (b := b) ha) h3 h1 h2 hT.no_tie
  exact ⟨⟨ε, hε, fun γ g0 g1 => (h γ g0 g1).2⟩, ⟨ε, hε, fun γ g0 g1 => (h γ g0 g1).1⟩⟩

/-- **Independent Gumbel shocks.** Both parts of `logit_crra` hold for an actual shock law. -/
theorem gumbel_crra {n : ℕ} {T : TwoPeriod (Fin (n + 1)) X S} (hT : T.Regular) {κ : ℝ}
    (hκ : 0 < κ) :
    SmallRiskUnique T (Measure.pi fun _ => gumbel κ) ∧ ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃ (d : S → Fin (n + 1) → Bool) (q : Quotes (Fin (n + 1)))
        (o : X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) (Fin (n + 1))),
        T.Equilibrium (Measure.pi fun _ => gumbel κ) (crra γ) d q o :=
  logit_crra hT (gumbel_noTies hκ) hκ.le (choiceLaw_gumbel hκ n)

/-- The economy of `endogenous_multiplicity` is regular and has several equilibria for every small
coefficient. -/
theorem not_smallRiskUnique {M : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hP : ExchangeableNoise (arum M)) (hne : ¬ ∃ κ, 0 ≤ κ ∧ arum M = logit κ) {β δ : ℝ}
    (hβ : 0 < β) (hβδ : β < δ) : ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧
      T.Regular ∧ ¬ SmallRiskUnique T M := by
  obtain ⟨T, h1, h2, -, h3, h4, h5, h6, h7, h8, ε, hε, h⟩ :=
    endogenous_multiplicity hties hP hne hβ hβδ
  refine ⟨T, h1, h2, ⟨h5, h6, h7, h8⟩, ?_⟩
  rintro ⟨ε', hε', h'⟩
  have hm : 0 < min ε ε' := lt_min hε hε'
  obtain ⟨q, o, k1, -, -, k4, -⟩ := (h 0 le_rfl hε).1
  have hs := (h' 0 le_rfl hε' _ _ _ _ _ _ (k1 0) (k1 1)).2
  have hres : (T.auction (crra 0) T.rule).resid = 0 := by
    show (1 - (1 : ℝ)) * T.due = 0; ring
  have hex : ∀ i, ∃ c, (q i).bid.IsPriceAt (T.debt 1) c := fun i => by
    refine Book.exists_priceAt h4 ?_
    have := (k1 i).auction.covers_bid 1
    rw [hres, sub_zero] at this
    exact this
  obtain ⟨c, hc⟩ := hex 0
  obtain ⟨c', hc'⟩ := hex 1
  exact k4 0 1 (by decide) _ h4 le_rfl c c' hc hc' (hs.2.1 _ c c' ⟨1, le_rfl⟩ hc hc')

/-- **Characterisation for i.i.d. shocks.** Let the shocks to three debt levels be independent draws
from an atomless law with full support, and let the government be more impatient than the lenders.
Small risk aversion makes the equilibrium unique in every regular two-period economy if and only if
choice probabilities are logit. -/
theorem iid_characterisation (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) :
    (∀ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β → T.δ = δ → T.Regular →
        SmallRiskUnique T (iid ν)) ↔ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ := by
  have : IsProbabilityMeasure (iid ν) := by unfold iid; infer_instance
  have hties : NoTies (iid ν) := noTies_pi ν fun a => measure_singleton a
  constructor
  · intro h
    by_contra hne
    obtain ⟨T, h1, h2, h3, h4⟩ := not_smallRiskUnique hties (iid_exchangeable ν) hne hβ hβδ
    exact h4 (h T h1 h2 h3)
  · rintro ⟨κ, hκ, hM⟩ T _ _ hT
    exact (logit_crra hT hties hκ hM).1

/-- **Normal shocks.** With independent normal shocks of any variance there is one two-period
economy with endogenous default, positive consumption and three equilibria of the paper's auction
for every CRRA and every CARA coefficient below some `ε > 0`. -/
theorem normal_endogenous (m : ℝ) {σ2 : NNReal} (hσ : σ2 ≠ 0) {β δ : ℝ} (hβ : 0 < β)
    (hβδ : β < δ) :
    ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.Regular ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ThreeAuctionEquilibria T (iid (gaussianReal m σ2)) (crra γ) T.rule ∧
        ThreeAuctionEquilibria T (iid (gaussianReal m σ2)) (cara γ) T.rule := by
  have : NullSingletonClass (gaussianReal m σ2) := nullSingletonClass_gaussianReal hσ
  have : (gaussianReal m σ2).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' m hσ).isOpenPosMeasure
  have : IsProbabilityMeasure (iid (gaussianReal m σ2)) := by unfold iid; infer_instance
  obtain ⟨T, h1, h2, -, -, -, h5, h6, h7, h8, h⟩ := endogenous_multiplicity
    (noTies_pi _ fun a => measure_singleton a) (iid_exchangeable (gaussianReal m σ2))
    (lightTail_not_logit _ fun a => integrable_exp_mul_gaussianReal a) hβ hβδ
  exact ⟨T, h1, h2, ⟨h5, h6, h7, h8⟩, h⟩

end OR02
