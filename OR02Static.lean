import OR02Classification

/-!
# O-R02, the conjecture for fixed continuation values and independent shocks

The setting of the conjecture in the paper: `V` and `Q` are given and do not depend on risk
aversion. With independent shocks and at least three debt levels, uniqueness for small risk
aversion in every economy is equivalent to a (translated) Gumbel law.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OR02

open OR01

/-- Three equilibria of the auction with fixed continuation values and pairwise different bids. -/
def ThreeGrid {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]
    (E : Economy ι X S) (P : ChoiceLaw ι) (u : ℝ → ℝ) : Prop :=
  ∃ (p : Fin 3 → ι → ℝ) (π : Fin 3 → X → ι → ℝ), (∀ i, IsEquilibrium E P u (p i) (π i)) ∧
    ∃ k, E.inc k ≠ 0 ∧ Function.Injective fun i => p i k

namespace WideParams

variable (A : WideParams) (n : ℕ)

/-- Continuation values computed under risk neutrality and kept fixed while `γ` varies. -/
theorem three_of_crossing_static {M : Measure (Fin (n + 3) → ℝ)} [IsProbabilityMeasure M]
    (hties : NoTies M) (hpos : ∀ v j, 0 < choiceLaw M v j) {a b s1 s2 D : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1)
    (e1 : A.δ * (A.k2 + (A.k1 - A.k2) * a) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = s1)
    (e2 : A.δ * (A.k2 + (A.k1 - A.k2) * b) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = s2)
    (e3 : A.δ * A.k2 * A.n2 - A.β * (A.k2 * A.n2 + (A.k1 - A.k2) * A.τ2) = D)
    (r1 : shareN (choiceLaw M) (Fin.append
      (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, s1, s1 + D]) < a)
    (r2 : b < shareN (choiceLaw M) (Fin.append
      (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, s2, s2 + D]))
    {U : ℝ → ℝ → ℝ} (hU : LinearLimit U 1 (Set.Icc 1 (A.top n))) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ThreeGrid (A.eco n fun c => c) (choiceLaw M) (U γ) := by
  set E := A.eco n fun c => c with hE
  have hsc : Continuous fun v => shareN (choiceLaw M) v :=
    (continuous_choiceLaw hties _).div ((continuous_choiceLaw hties _).add
      (continuous_choiceLaw hties _)) fun v => (add_pos (hpos _ _) (hpos _ _)).ne'
  have hshift : ∀ v (c : ℝ), shareN (choiceLaw M) (fun i => v i + c) = shareN (choiceLaw M) v :=
    fun v c => by unfold shareN; simp only [choiceLaw_add_const]
  have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
  set lin := fun ρ => E.val (fun c => c) (A.bids n 0 ρ) () with hlin
  have r1' : shareN (choiceLaw M) (lin a) < a := by
    rw [hlin]; simp only
    rw [funext (A.linear_val n e1 e3), hshift]; exact r1
  have r2' : b < shareN (choiceLaw M) (lin b) := by
    rw [hlin]; simp only
    rw [funext (A.linear_val n e2 e3), hshift]; exact r2
  obtain ⟨ta, hta, ka⟩ := Metric.eventually_nhds_iff.1
    (hsc.continuousAt.eventually_lt continuousAt_const r1')
  obtain ⟨tb, htb, kb⟩ := Metric.eventually_nhds_iff.1
    (continuousAt_const.eventually_lt hsc.continuousAt r2')
  set τ := min ta tb with hτ
  have hτp : 0 < τ := lt_min hta htb
  set L := A.top n with hL
  have hL1 : 1 ≤ L := by
    have := A.top_ge n; have := A.h1; have := A.h2
    have : 0 ≤ (n : ℝ) * A.K := mul_nonneg (Nat.cast_nonneg n) A.hK.le
    linarith
  have hLp : 0 < L := by linarith
  set η := τ / (2 * L) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η * L < τ := by
    have : η * L = τ / 2 := by rw [hη]; field_simp
    linarith
  obtain ⟨ε, hε, h⟩ := hU η hη0
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hN := h γ g0 g1
  have hcl : ∀ c ∈ Set.Icc 1 L, |U γ c - c - (U γ 1 - 1)| ≤ η * L := by
    intro c hc
    have := hN c hc 1 ⟨le_rfl, hL1⟩
    unfold Economy.bend at this
    rw [show U γ c - c - (U γ 1 - 1) = U γ c - 1 * c - (U γ 1 - 1 * 1) by ring]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
    rw [abs_of_nonneg (by linarith [hc.1])]; linarith [hc.2]
  have hclose : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      dist (fun i => E.val (U γ) (A.bids n 0 ρ) () i + -(U γ 1 - 1)) (lin ρ) < τ := by
    intro ρ hρ
    rw [dist_pi_lt_iff hτp]
    intro i
    have hc := hcl _ (A.cons_range n (fun c => c) _ (A.bids_mem n hρ) () i)
    rw [Real.dist_eq]
    have e : E.val (U γ) (A.bids n 0 ρ) () i + -(U γ 1 - 1) - lin ρ i
        = U γ (E.cons (A.bids n 0 ρ) () i) - E.cons (A.bids n 0 ρ) () i - (U γ 1 - 1) := by
      rw [hlin]; simp only [Economy.val]; ring
    rw [e]
    exact hc.trans_lt hη2
  have c1 : shareN (choiceLaw M) (E.val (U γ) (A.bids n 0 a) ()) < a := by
    rw [← hshift _ (-(U γ 1 - 1))]
    exact ka ((hclose a haI).trans_le (min_le_left _ _))
  have c2 : b < shareN (choiceLaw M) (E.val (U γ) (A.bids n 0 b) ()) := by
    rw [← hshift _ (-(U γ 1 - 1))]
    exact kb ((hclose b hbI).trans_le (min_le_right _ _))
  have hUc : ContinuousOn (U γ) (Set.Icc 1 L) := hN.continuousOn hη0.le
  have hcont : ContinuousOn (fun ρ => shareN (choiceLaw M) (E.val (U γ) (A.bids n 0 ρ) ()))
      (Set.Icc 0 1) := by
    refine hsc.comp_continuousOn (continuousOn_pi.2 fun j => ?_)
    refine ContinuousOn.add (hUc.comp ?_ fun ρ hρ => A.cons_range n _ _ (A.bids_mem n hρ) () j)
      continuousOn_const
    exact (continuous_const.add ((E.continuous_revenue j).comp (A.continuous_bids n))).continuousOn
  obtain ⟨x, hx, hm⟩ := three_roots hcont (fun ρ _ => shareN_mem hpos _) ha hab hb c1 c2
  choose p0 H using fun i => A.grid_equilibrium n hpos (fun c => c) (U γ) (hx i).2
  refine ⟨_, _, H, Fin.natAdd n 1, ?_, fun i i' hii => ?_⟩
  · rw [(A.wide_inc n fun c => c).2.1]; exact A.h1.ne'
  · simp only [bids_right, Matrix.cons_val_one, Matrix.cons_val_zero] at hii
    have h9 := mul_left_cancel₀ A.hδ.ne' hii
    have h10 : (A.k1 - A.k2) * x i = (A.k1 - A.k2) * x i' := by linarith
    exact hm.injective (mul_left_cancel₀ (sub_pos.2 A.h4).ne' h10)

end WideParams

/-- **Fixed continuation values, any number `n + 3` of debt levels.** If the choice law of
independent shocks is not logit, one economy with bond values between zero and one and positive
consumption has three equilibria for all small CRRA and CARA coefficients, including zero. -/
theorem static_levels (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] (hne : ¬ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ) {β δ : ℝ} (hβ : 0 < β)
    (hβδ : β < δ) :
    ∃ E : Economy (Fin (n + 3)) Unit (Fin 3), E.β = β ∧ E.δ = δ ∧ (∀ s j, 0 ≤ E.Q s j ∧ E.Q s j ≤ 1) ∧
      (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ThreeGrid E (choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν)) (crra γ) ∧
        ThreeGrid E (choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν)) (cara γ) := by
  have hν : ∀ a, ν {a} = 0 := fun a => measure_singleton a
  have hties := noTies_pi (ι := Fin (n + 3)) ν hν
  have hpos : ∀ v j, 0 < choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν) v j := choiceLaw_pos
  obtain ⟨A, rfl, rfl, a, b, s1, s2, D, ha0, hab, hb1, e1, e2, e3, hK1, hK2⟩ :=
    exists_design n ν hne hβ hβδ
  obtain ⟨ε₁, hε₁, k₁⟩ := A.three_of_crossing_static n hties hpos ha0 hab hb1 e1 e2 e3 hK1 hK2
    (U := crra) (crra_linearLimit one_pos)
  obtain ⟨ε₂, hε₂, k₂⟩ := A.three_of_crossing_static n hties hpos ha0 hab hb1 e1 e2 e3 hK1 hK2
    (U := cara) (cara_linearLimit _ _)
  refine ⟨A.eco n fun c => c, rfl, rfl, fun s j => ?_, fun p hp x j => ?_, min ε₁ ε₂,
    lt_min hε₁ hε₂, fun γ g0 g1 => ⟨k₁ γ g0 (g1.trans_le (min_le_left _ _)),
      k₂ γ g0 (g1.trans_le (min_le_right _ _))⟩⟩
  · show 0 ≤ (if _ then (1 : ℝ) else 0) ∧ (if _ then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  · refine one_pos.trans_le (A.cons_range n _ p (fun k => ?_) x j).1
    obtain ⟨⟨i, hi⟩, i', hi'⟩ := hp k
    have q := (A.wide n).EQ_mem (fun c => c) (A.wide n).rule i
    have q' := (A.wide n).EQ_mem (fun c => c) (A.wide n).rule i'
    exact ⟨(mul_nonneg A.hδ.le q.1).trans hi, hi'.trans (mul_le_of_le_one_right A.hδ.le q'.2)⟩

/-- **The static conjecture for independent shocks.** `V` and `Q` are given and do not depend on
risk aversion. For every number `n + 3` of debt levels the following are equivalent for an atomless
law `ν` of full support.
1. In every economy with positive consumption at all break-even bids there is exactly one equilibrium
   for all small CRRA coefficients.
2. The same for economies with bond values between zero and one, three future states and no private
   information, and with given discount factors `β < δ`.
3. `ν` is a translate of a Gumbel law. -/
theorem static_classification (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] [ν.IsOpenPosMeasure] {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) :
    List.TFAE [
      ∀ (X S : Type) [Fintype X] [Fintype S] (E : Economy (Fin (n + 3)) X S),
        (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) → ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
          ∃! e : (Fin (n + 3) → ℝ) × (X → Fin (n + 3) → ℝ),
            IsEquilibrium E (choiceLaw (Measure.pi fun _ => ν)) (crra γ) e.1 e.2,
      ∀ E : Economy (Fin (n + 3)) Unit (Fin 3), E.β = β → E.δ = δ →
        (∀ s j, 0 ≤ E.Q s j ∧ E.Q s j ≤ 1) → (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) →
        ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
          ∃! e : (Fin (n + 3) → ℝ) × (Unit → Fin (n + 3) → ℝ),
            IsEquilibrium E (choiceLaw (Measure.pi fun _ => ν)) (crra γ) e.1 e.2,
      ∃ κ, 0 < κ ∧ ∃ m : ℝ, ν = (gumbel κ).map (· + m)] := by
  have hν : ∀ a, ν {a} = 0 := fun a => measure_singleton a
  tfae_have 1 → 2 := fun h E _ _ _ hpos => h Unit (Fin 3) E hpos
  tfae_have 2 → 3 := by
    intro h
    by_contra hcon
    have hne : ¬ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ := by
      rintro ⟨κ, h0, h1⟩
      have h1' : choiceLaw (Measure.pi fun _ : Fin 3 => ν) = logit κ := h1
      have h2 := three_logit_pos hν h0 h1'
      exact hcon ⟨κ, h2, (three_logit_iff_gumbel h2).1 h1'⟩
    obtain ⟨E, e1, e2, e3, e4, ε, hε, H⟩ := static_levels n ν hne hβ hβδ
    obtain ⟨ε', hε', H'⟩ := h E e1 e2 e3 e4
    obtain ⟨p, π, hp, k, -, hinj⟩ := (H 0 le_rfl hε).1
    have hu := (H' 0 le_rfl hε').unique (y₁ := (p 0, π 0)) (y₂ := (p 1, π 1)) (hp 0) (hp 1)
    have h01 : (0 : Fin 3) = 1 := hinj (congrFun (congrArg Prod.fst hu) k)
    exact absurd h01 (by decide)
  tfae_have 3 → 1 := by
    rintro ⟨κ, h0, hm⟩ X S _ _ E hpos
    rw [logit_of_three h0 ((three_logit_iff_gumbel h0).2 hm) (n + 2)]
    exact crra_existsUnique E h0.le hpos
  tfae_finish

end OR02
