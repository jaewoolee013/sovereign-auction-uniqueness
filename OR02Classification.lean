import OR02Yellott

/-!
# O-R02, classification for independent shocks

For every number of debt levels from three on, uniqueness for small risk aversion holds in all
regular two-period economies exactly when the shocks have a (translated) Gumbel law. The condition
does not depend on the number of levels. With two levels a square integrable density is enough.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OR02

open OR01

/-- Independent shocks never make the choice among three levels uniform for all values. -/
lemma three_logit_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ a, ν {a} = 0) {κ : ℝ}
    (hκ : 0 ≤ κ) (h : choiceLaw (Measure.pi fun _ : Fin 3 => ν) = logit κ) : 0 < κ := by
  refine lt_of_le_of_ne hκ fun h0 => ?_
  subst h0
  have h' : choiceLaw (Measure.pi fun _ : Fin (1 + 2) => ν) = logit 0 := h
  have hw : ∀ i : Fin 1, Tendsto (fun K : ℕ => (fun _ : Fin 1 => -(K : ℝ)) i) atTop atBot := fun _ =>
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hj : ∀ j : Fin 2, choiceLaw (Measure.pi fun _ : Fin 2 => ν) 0 j = 1 / 3 := fun j => by
    have h1 := tendsto_drop (n := 1) (m := 2) ν hw 0 j
    have h2 : ∀ K : ℕ, choiceLaw (Measure.pi fun _ : Fin (1 + 2) => ν)
        (Fin.append (fun _ : Fin 1 => -(K : ℝ)) 0) (Fin.natAdd 1 j) = 1 / 3 := fun K => by
      have h3 := congrFun (congrFun h' (Fin.append (fun _ : Fin 1 => -(K : ℝ)) 0)) (Fin.natAdd 1 j)
      refine h3.trans ?_
      simp [logit]
    simp_rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hs := sum_choiceLaw (noTies_pi (ι := Fin 2) ν hν) 0
  rw [Fin.sum_univ_two, hj, hj] at hs
  norm_num at hs

/-- **Classification.** Let the shocks to the `n + 3` debt levels be independent draws from an
atomless law `ν` of full support, and let the government be more impatient than the lenders. The
following are equivalent.
1. Every regular two-period economy with endogenous default and discount factors `β`, `δ` has at most
   one equilibrium outcome for all small CRRA coefficients.
2. The same without restriction on the discount factors and on private information about spending.
3. The choice probabilities among the `n + 3` levels are logit.
4. `ν` is a translate of a Gumbel law.

The last condition does not involve the number of levels. -/
theorem classification (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) :
    List.TFAE [
      ∀ T : TwoPeriod (Fin (n + 3)) Unit (Fin 3), T.β = β → T.δ = δ → T.Regular →
        SmallRiskUnique T (Measure.pi fun _ => ν),
      ∀ (X S : Type) [Fintype X] [Fintype S] (T : TwoPeriod (Fin (n + 3)) X S), T.Regular →
        SmallRiskUnique T (Measure.pi fun _ => ν),
      ∃ κ, 0 < κ ∧ choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν) = logit κ,
      ∃ κ, 0 < κ ∧ ∃ m : ℝ, ν = (gumbel κ).map (· + m)] := by
  have hν : ∀ a, ν {a} = 0 := fun a => measure_singleton a
  tfae_have 1 → 4 := by
    intro h
    by_contra hcon
    have hne : ¬ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ := by
      rintro ⟨κ, h0, h1⟩
      have h1' : choiceLaw (Measure.pi fun _ : Fin 3 => ν) = logit κ := h1
      have h2 := three_logit_pos hν h0 h1'
      exact hcon ⟨κ, h2, (three_logit_iff_gumbel h2).1 h1'⟩
    obtain ⟨T, e1, e2, e3, e4, ε, hε, H⟩ := levels_multiplicity n ν hne hβ hβδ
    exact ThreeOutcomes.not_unique hε (fun γ g0 g1 => (H γ g0 g1).1) (h T e1 e2 e4)
  tfae_have 4 → 3 := by
    rintro ⟨κ, h0, hm⟩
    exact ⟨κ, h0, logit_of_three h0 ((three_logit_iff_gumbel h0).2 hm) (n + 2)⟩
  tfae_have 3 → 2 := by
    rintro ⟨κ, h0, h1⟩ X S _ _ T hT
    exact (logit_crra hT (noTies_pi _ hν) h0.le h1).1
  tfae_have 2 → 1 := fun h T _ _ hT => h Unit (Fin 3) T hT
  tfae_finish

end OR02
