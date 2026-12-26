import OR01Pair
import OR02Character
import OR02Gumbel
import OR02Perpetual

/-!
# O-R02, two debt levels with independent shocks

With two alternatives the ratio of the choice probabilities of independent identically distributed
shocks is a function of the difference of the two values, whatever the law. This function is locally
Lipschitz as soon as the shocks have a square integrable density. So with two debt levels the
uniqueness result does not need logit shocks; three debt levels are the smallest number for which it
does.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OR02

open OR01 OR01.Economy

variable {X S : Type*} [Fintype X] [Fintype S]

/-- Two debt levels, one economy, one utility function: a version of `existsUnique_pair` with
explicit constants. `M` bounds the difference of the two values, `L` is a Lipschitz constant of the
odds on `[-M, M]`. -/
theorem existsUnique_pair_explicit (E : Economy (Fin 2) X S) {P : ChoiceLaw (Fin 2)} {f : ℝ → ℝ}
    (hP : RatioLaw P f) {m η l Δ W L : ℝ} {u : ℝ → ℝ} {C : Set ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hN : NearLinear u m η C)
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + Δ)
    (hC : ∀ p ∈ (box l Δ : Set (Fin 2 → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hW : |E.β * E.EV 1 - E.β * E.EV 0| ≤ W) (hL0 : 0 ≤ L)
    (hL : ∀ s t : ℝ, |s| ≤ |m| * (2 * ((|l| + |l + Δ|) * E.size)) + 2 * ((|l| + |l + Δ|) * E.size) + W →
      |t| ≤ |m| * (2 * ((|l| + |l + Δ|) * E.size)) + 2 * ((|l| + |l + Δ|) * E.size) + W →
      |f s - f t| ≤ L * |s - t|)
    (hsmall : |E.δ * E.EQ 1 - E.δ * E.EQ 0| * L * (2 * E.size) * η < 1) :
    ∃! e : (Fin 2 → ℝ) × (X → Fin 2 → ℝ), IsEquilibrium E P u e.1 e.2 := by
  have hs := E.size_nonneg
  set D := |E.δ * E.EQ 1 - E.δ * E.EQ 0| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set R := (|l| + |l + Δ|) * E.size with hR
  have hR0 : 0 ≤ R := by positivity
  set M := |m| * (2 * R) + 2 * R + W with hM
  have hrev : ∀ p ∈ (box l Δ : Set (Fin 2 → ℝ)), ∀ j, |E.revenue p j| ≤ R := by
    intro p hp j
    have h1 := E.abs_revenue_sub_le (fun _ => 0) p j
    have h2 : E.revenue (fun _ => 0) j = 0 := by unfold revenue; simp
    rw [h2, sub_zero] at h1
    refine h1.trans ?_
    rw [hR, mul_comm]
    unfold size
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := hp i (Set.mem_univ i)
    rw [sub_zero, abs_le]
    constructor
    · linarith [neg_abs_le l, abs_nonneg (l + Δ), this.1]
    · linarith [le_abs_self (l + Δ), abs_nonneg l, this.2]
  set A := D * L * (2 * E.size) with hA
  have hA0 : 0 ≤ A := by positivity
  have hval : ∀ p ∈ (box l Δ : Set (Fin 2 → ℝ)), ∀ x, |E.val u p x 1 - E.val u p x 0| ≤ M := by
    intro p hp x
    have c1 := hN _ (hC p hp x 1) _ (hC p hp x 0)
    have d1 : E.cons p x 1 - E.cons p x 0 = E.revenue p 1 - E.revenue p 0 := by unfold Economy.cons; ring
    rw [d1] at c1
    have r1 := hrev p hp 1
    have r0 := hrev p hp 0
    have r2 : |E.revenue p 1 - E.revenue p 0| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
    have e2 : E.val u p x 1 - E.val u p x 0 = m * (E.revenue p 1 - E.revenue p 0)
        + (bend u m (E.cons p x 1) - bend u m (E.cons p x 0))
        + (E.β * E.EV 1 - E.β * E.EV 0) := by
      rw [val_eq u m p x 1, val_eq u m p x 0]; ring
    rw [e2]
    refine (abs_add_three _ _ _).trans ?_
    have t1 : |m * (E.revenue p 1 - E.revenue p 0)| ≤ |m| * (2 * R) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left r2 (abs_nonneg _)
    have t2 : η * |E.revenue p 1 - E.revenue p 0| ≤ 2 * R :=
      (mul_le_mul hη1 r2 (abs_nonneg _) zero_le_one).trans (by linarith)
    linarith
  set K : Set (Fin 2 → ℝ) := {p ∈ (box l Δ : Set (Fin 2 → ℝ)) | ∀ k, k ∉ E.inner → p k = E.δ * E.EQ k} with hK
  have hmaps : ∀ p, E.bidMap P u p ∈ K := fun p =>
    ⟨E.bidMap_mem_box hP.pos _ p hQ, fun k hk => bidMap_pinned hP.pos p hk⟩
  have hc1 : A * η < 1 := by rw [hA]; linarith [hsmall]
  have hlip : ∀ p ∈ K, ∀ p' ∈ K,
      dist (E.bidMap P u p') (E.bidMap P u p) ≤ A * η * dist p' p := by
    intro p hp p' hp'
    rw [dist_pi_le_iff (by positivity)]
    intro k
    rw [Real.dist_eq]
    refine (bidMap_pair_lip hP hη0 hL0 hN le_rfl hL (hC p hp.1) (hC p' hp'.1) (hval p hp.1)
      (hval p' hp'.1) (fun k hk => by rw [hp.2 k hk, hp'.2 k hk]) k).trans (le_of_eq ?_)
    rw [hA]; ring
  -- Banach fixed point theorem on the closed set `K`
  have hKc : IsComplete K := by
    have h1 : IsClosed K := by
      have : K = (box l Δ : Set (Fin 2 → ℝ)) ∩ ⋂ k, {p | k ∉ E.inner → p k = E.δ * E.EQ k} := by
        ext p
        simp only [hK, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [this]
      refine IsClosed.inter ?_ (isClosed_iInter fun k => ?_)
      · exact isClosed_set_pi fun _ _ => isClosed_Icc
      · by_cases hk : k ∈ E.inner
        · simp [hk]
        · simp only [hk, not_false_eq_true, true_implies]
          exact isClosed_eq (continuous_apply k) continuous_const
    exact h1.isComplete
  have hmt : Set.MapsTo (E.bidMap P u) K K := fun p _ => hmaps p
  have hcon : ContractingWith ⟨A * η, by positivity⟩ (hmt.restrict _ K K) := by
    refine ⟨NNReal.coe_lt_coe.1 hc1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    exact hlip b.1 b.2 a.1 a.2
  obtain ⟨p, hpK, hfix, -⟩ := hcon.exists_fixedPoint' hKc hmt (hmaps 0) (edist_ne_top _ _)
  have hfix' : E.bidMap P u p = p := hfix
  refine ⟨(p, fun x j => P (E.val u p x) j),
    (E.isEquilibrium_iff hP.pos _ _ _).2 ⟨hfix'.symm, rfl⟩, ?_⟩
  rintro ⟨q, π⟩ hq
  obtain ⟨hq1, hq2⟩ := (E.isEquilibrium_iff hP.pos _ _ _).1 hq
  simp only at hq1 hq2
  have hqK : q ∈ K := by rw [hq1]; exact hmaps q
  have h2 := hlip p hpK q hqK
  rw [← hq1, hfix'] at h2
  have h3 : dist q p = 0 := by
    have := dist_nonneg (x := q) (y := p)
    nlinarith
  have hqp : q = p := dist_eq_zero.1 h3
  rw [Prod.mk.injEq]
  exact ⟨hqp, by rw [hq2, hqp]⟩


/-- The auction of a regular two-period economy with two debt levels has exactly one equilibrium for
all small coefficients of risk aversion, also though the continuation values change with it. -/
theorem TwoPeriod.existsUnique_pair (T : TwoPeriod (Fin 2) X S) {P : ChoiceLaw (Fin 2)} {f : ℝ → ℝ}
    (hP : RatioLaw P f) (hf : LocLip f) {U : ℝ → ℝ → ℝ} {a b : ℝ} (hU : LinearLimit U 1 (Set.Icc a b))
    (hC : ∀ p : Fin 2 → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) → ∀ x j,
      (T.auction (fun c => c) T.rule).cons p x j ∈ Set.Icc a b)
    (h1 : ∀ s, T.out s ∈ Set.Icc a b) (h2 : ∀ s j, T.y2 s - T.debt j ∈ Set.Icc a b) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃! e : (Fin 2 → ℝ) × (X → Fin 2 → ℝ),
      IsEquilibrium (T.auction (U γ) T.rule) P (U γ) e.1 e.2 := by
  set E := T.auction (fun c => c) T.rule with hE
  have hs := E.size_nonneg
  have hδ := T.δ_pos
  set W := |T.β| * (2 * (b - a)) with hW
  set M := |(1 : ℝ)| * (2 * ((|(0 : ℝ)| + |0 + T.δ|) * E.size))
    + 2 * ((|(0 : ℝ)| + |0 + T.δ|) * E.size) + W with hM
  obtain ⟨L, hL0, hL⟩ := hf M
  set A := T.δ * L * (2 * E.size) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨ε, hε, h⟩ := hU (1 / (A + 2)) (by positivity)
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hN := h γ g0 g1
  have hη2 : 1 / (A + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hη1 : 1 / (A + 2) ≤ 1 := by linarith
  have hopt : MonotoneOn (U γ) (Set.Icc a b) := by
    intro c hc c' hc' hcc
    have h3 := (abs_le.1 (hN c' hc' c hc)).1
    have h4 := mul_le_mul_of_nonneg_right hη2 (abs_nonneg (c' - c))
    rw [abs_of_nonneg (sub_nonneg.2 hcc)] at h3 h4
    unfold bend at h3
    linarith
  have hQ : ∀ j, 0 ≤ (T.auction (U γ) T.rule).δ * (T.auction (U γ) T.rule).EQ j ∧
      (T.auction (U γ) T.rule).δ * (T.auction (U γ) T.rule).EQ j ≤ 0 + T.δ := fun j => by
    have hq := T.EQ_mem (U γ) T.rule j
    exact ⟨mul_nonneg hδ.le hq.1, by rw [zero_add]; exact mul_le_of_le_one_right hδ.le hq.2⟩
  have hgap : ∀ c ∈ Set.Icc a b, ∀ c' ∈ Set.Icc a b, |U γ c - U γ c'| ≤ 2 * (b - a) := by
    intro c hc c' hc'
    have := hN c hc c' hc'
    unfold bend at this
    have h3 : |c - c'| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]
    have h4 : 1 / (A + 2) * |c - c'| ≤ b - a :=
      (mul_le_of_le_one_left (abs_nonneg _) hη1).trans h3
    have h5 : U γ c - U γ c' = (U γ c - 1 * c - (U γ c' - 1 * c')) + (c - c') := by ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hro := T.rule_optimal hopt h1 h2
  refine existsUnique_pair_explicit (T.auction (U γ) T.rule) hP (l := 0) (Δ := T.δ) (W := W)
    (by positivity) hη1 hN hQ (fun p hp x j => ?_) ?_ hL0 hL ?_
  · refine hC p (fun k => ?_) x j
    have := hp k (Set.mem_univ k)
    rw [zero_add] at this
    exact this
  · have e : (T.auction (U γ) T.rule).β * (T.auction (U γ) T.rule).EV 1
        - (T.auction (U γ) T.rule).β * (T.auction (U γ) T.rule).EV 0
        = T.β * ∑ s, T.pr s * ((T.auction (U γ) T.rule).V s 1 - (T.auction (U γ) T.rule).V s 0) := by
      unfold EV
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun s _ => by rw [mul_sub]; rfl
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s, |T.pr s * ((T.auction (U γ) T.rule).V s 1 - (T.auction (U γ) T.rule).V s 0)|
        ≤ ∑ s, T.pr s * (2 * (b - a)) := by
          refine sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (T.pr_nonneg s)]
          refine mul_le_mul_of_nonneg_left ?_ (T.pr_nonneg s)
          rw [T.value_eq_max hro, T.value_eq_max hro]
          refine (abs_max_sub_max_le_abs _ _ _).trans ?_
          exact hgap _ (h2 s 1) _ (h2 s 0)
      _ = 2 * (b - a) := by rw [← sum_mul, T.pr_sum, one_mul]
  · have hd : |(T.auction (U γ) T.rule).δ * (T.auction (U γ) T.rule).EQ 1
        - (T.auction (U γ) T.rule).δ * (T.auction (U γ) T.rule).EQ 0| ≤ T.δ := by
      rw [abs_le]; constructor <;> linarith [(hQ 0).1, (hQ 0).2, (hQ 1).1, (hQ 1).2]
    have h6 : |(T.auction (U γ) T.rule).δ * (T.auction (U γ) T.rule).EQ 1
        - (T.auction (U γ) T.rule).δ * (T.auction (U γ) T.rule).EQ 0| * L
          * (2 * (T.auction (U γ) T.rule).size) ≤ A := by
      rw [hA]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hL0)
        (mul_nonneg zero_le_two (T.auction (U γ) T.rule).size_nonneg)
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-! ### The law of the difference of two independent draws -/

/-- Probability that the second draw exceeds the first by at most `t`. -/
noncomputable def gapCdf (ν : Measure ℝ) (t : ℝ) : ℝ := (ν.prod ν).real {z | z.2 ≤ t + z.1}

lemma measurableSet_gap (t : ℝ) : MeasurableSet {z : ℝ × ℝ | z.2 ≤ t + z.1} :=
  measurableSet_le (by fun_prop) (by fun_prop)

/-- Without ties the choice probabilities add up to one. -/
lemma sum_choiceLaw {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) (v : ι → ℝ) : ∑ j, choiceLaw M v j = 1 := by
  obtain ⟨J, hJ, hmeas⟩ := exists_best v
  simp_rw [← real_eq_choiceLaw hties v J hJ]
  have := sum_measureReal_preimage_singleton (μ := M) (f := J) univ fun j _ => hmeas j
  rw [coe_univ, Set.preimage_univ, probReal_univ] at this
  exact this

section

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma choiceLaw_zero (v : Fin 2 → ℝ) :
    choiceLaw (Measure.pi fun _ : Fin 2 => ν) v 0 = gapCdf ν (v 0 - v 1) := by
  unfold choiceLaw gapCdf
  rw [measureReal_def, measureReal_def,
    ← (measurePreserving_finTwoArrow ν).measure_preimage (measurableSet_gap _).nullMeasurableSet]
  congr 2
  ext ε
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, le_refl, true_and, Set.mem_preimage,
    MeasurableEquiv.finTwoArrow_apply]
  constructor <;> intro h <;> linarith

lemma choiceLaw_one (v : Fin 2 → ℝ) :
    choiceLaw (Measure.pi fun _ : Fin 2 => ν) v 1 = gapCdf ν (v 1 - v 0) := by
  unfold choiceLaw gapCdf
  have hsw := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).comp
    (measurePreserving_finTwoArrow ν)
  rw [measureReal_def, measureReal_def,
    ← hsw.measure_preimage (measurableSet_gap _).nullMeasurableSet]
  congr 2
  ext ε
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, le_refl, and_true, Set.mem_preimage,
    MeasurableEquiv.finTwoArrow_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  constructor <;> intro h <;> linarith

lemma gapCdf_strictMono [ν.IsOpenPosMeasure] : StrictMono (gapCdf ν) := by
  intro s t hst
  have hsub : {z : ℝ × ℝ | z.2 ≤ s + z.1} ⊆ {z | z.2 ≤ t + z.1} := fun z hz => by
    have h : z.2 ≤ s + z.1 := hz
    show z.2 ≤ t + z.1
    linarith
  have hd : gapCdf ν t - gapCdf ν s
      = (ν.prod ν).real ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1}) :=
    (measureReal_sdiff hsub (measurableSet_gap s)).symm
  have hopen : IsOpen {z : ℝ × ℝ | s + z.1 < z.2 ∧ z.2 < t + z.1} :=
    (isOpen_lt (f := fun z : ℝ × ℝ => s + z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun z : ℝ × ℝ => z.2) (g := fun z => t + z.1) (by fun_prop) (by fun_prop))
  have hpos : 0 < (ν.prod ν) ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1}) :=
    (hopen.measure_pos _ ⟨(0, (s + t) / 2), by constructor <;> simp <;> linarith⟩).trans_le
      (measure_mono fun z hz => ⟨hz.2.le, not_le.2 hz.1⟩)
  have : 0 < gapCdf ν t - gapCdf ν s := by
    rw [hd, measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨hpos, measure_lt_top _ _⟩
  linarith

/-- The odds of the first of two alternatives as a function of the difference of the values. -/
noncomputable def pairOdds (t : ℝ) : ℝ := gapCdf ν t / gapCdf ν (-t)

lemma gapCdf_pos [ν.IsOpenPosMeasure] (t : ℝ) : 0 < gapCdf ν t :=
  measureReal_nonneg.trans_lt (gapCdf_strictMono ν (show t - 1 < t by linarith))

lemma gapCdf_add_neg (hν : ∀ a, ν {a} = 0) (t : ℝ) : gapCdf ν t + gapCdf ν (-t) = 1 := by
  have h1 := choiceLaw_zero ν ![t, 0]
  have h2 := choiceLaw_one ν ![t, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub] at h1 h2
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => ν) := inferInstance
  have h3 := sum_choiceLaw (noTies_pi (ι := Fin 2) ν hν) ![t, 0]
  rw [Fin.sum_univ_two, h1, h2] at h3
  exact h3

/-- With two alternatives independent identically distributed shocks satisfy the assumption of
Section 4.2 of the paper: the ratio of the choice probabilities depends on the difference of the
values only. Nothing is assumed about the shape of the law. -/
theorem ratioLaw_pair [ν.IsOpenPosMeasure] (hν : ∀ a, ν {a} = 0) :
    RatioLaw (choiceLaw (Measure.pi fun _ : Fin 2 => ν)) (pairOdds ν) where
  pos := fun v j => by
    fin_cases j
    · show 0 < choiceLaw _ v 0
      rw [choiceLaw_zero]; exact gapCdf_pos ν _
    · show 0 < choiceLaw _ v 1
      rw [choiceLaw_one]; exact gapCdf_pos ν _
  sum_one := fun v => sum_choiceLaw (noTies_pi (ι := Fin 2) ν hν) v
  ratio := fun v i j => by
    have h0 := (gapCdf_pos ν 0).ne'
    have key : ∀ a b : Fin 2, a ≠ b → choiceLaw (Measure.pi fun _ : Fin 2 => ν) v a
        = gapCdf ν (v a - v b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      · exact choiceLaw_zero ν v
      · exact choiceLaw_one ν v
    unfold pairOdds
    by_cases hij : i = j
    · subst hij
      have hp : choiceLaw (Measure.pi fun _ : Fin 2 => ν) v i ≠ 0 := by
        fin_cases i
        · show choiceLaw _ v 0 ≠ 0
          rw [choiceLaw_zero]; exact (gapCdf_pos ν _).ne'
        · show choiceLaw _ v 1 ≠ 0
          rw [choiceLaw_one]; exact (gapCdf_pos ν _).ne'
      rw [div_self hp, sub_self, neg_zero, div_self h0]
    · rw [key i j hij, key j i (Ne.symm hij), neg_sub]
  mono := by
    intro s t hst
    unfold pairOdds
    have h1 := gapCdf_strictMono ν hst
    have h2 := gapCdf_strictMono ν (neg_lt_neg hst)
    exact div_lt_div₀ h1 h2.le (gapCdf_pos ν _).le (gapCdf_pos ν _)

/-- The odds are locally Lipschitz if the law of the difference has a Lipschitz distribution
function. -/
lemma pairOdds_locLip [ν.IsOpenPosMeasure] {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s t, s ≤ t → gapCdf ν t - gapCdf ν s ≤ K * (t - s)) : LocLip (pairOdds ν) := by
  intro M
  have hm := (gapCdf_strictMono ν).monotone
  have hc := gapCdf_pos ν (-M)
  have h1 : ∀ t, gapCdf ν t ≤ 1 := fun t => measureReal_le_one
  -- it is enough to treat ordered arguments
  have key : ∀ s t : ℝ, |s| ≤ M → |t| ≤ M → s ≤ t →
      |pairOdds ν s - pairOdds ν t| ≤ 2 * K / gapCdf ν (-M) ^ 2 * |s - t| := by
    intro s t hs ht hst
    have a1 := gapCdf_pos ν (-s)
    have a2 := gapCdf_pos ν (-t)
    have b1 : gapCdf ν (-M) ≤ gapCdf ν (-s) := hm (by linarith [(abs_le.1 hs).2])
    have b2 : gapCdf ν (-M) ≤ gapCdf ν (-t) := hm (by linarith [(abs_le.1 ht).2])
    have d1 := hK s t hst
    have d2 := hK (-t) (-s) (by linarith)
    have m1 := hm hst
    have m2 := hm (neg_le_neg hst)
    have e : pairOdds ν s - pairOdds ν t
        = -((gapCdf ν t - gapCdf ν s) * gapCdf ν (-t)
            + gapCdf ν t * (gapCdf ν (-s) - gapCdf ν (-t)))
          / (gapCdf ν (-s) * gapCdf ν (-t)) := by
      unfold pairOdds
      field_simp
      ring
    have n0 : 0 ≤ (gapCdf ν t - gapCdf ν s) * gapCdf ν (-t)
        + gapCdf ν t * (gapCdf ν (-s) - gapCdf ν (-t)) := by
      have := (gapCdf_pos ν t).le
      have h3 := mul_nonneg (sub_nonneg.2 m1) a2.le
      have h4 := mul_nonneg this (sub_nonneg.2 m2)
      linarith
    have n1 : (gapCdf ν t - gapCdf ν s) * gapCdf ν (-t)
        + gapCdf ν t * (gapCdf ν (-s) - gapCdf ν (-t)) ≤ 2 * K * (t - s) := by
      have h3 : (gapCdf ν t - gapCdf ν s) * gapCdf ν (-t) ≤ gapCdf ν t - gapCdf ν s :=
        mul_le_of_le_one_right (sub_nonneg.2 m1) (h1 _)
      have h4 : gapCdf ν t * (gapCdf ν (-s) - gapCdf ν (-t)) ≤ gapCdf ν (-s) - gapCdf ν (-t) :=
        mul_le_of_le_one_left (sub_nonneg.2 m2) (h1 _)
      linarith
    rw [e, abs_div, abs_neg, abs_of_nonneg n0, abs_of_pos (mul_pos a1 a2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hst), div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.2 hst)) n1 (by positivity) ?_
    rw [sq]
    exact mul_le_mul b1 b2 hc.le a1.le
  refine ⟨2 * K / gapCdf ν (-M) ^ 2, by positivity, fun s t hs ht => ?_⟩
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · rw [abs_sub_comm, abs_sub_comm s t]; exact key t s ht hs h

end

/-- A square integrable density makes the distribution function of the difference Lipschitz. -/
lemma gapCdf_lipschitz {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) {K : ℝ≥0}
    (hK : ∫⁻ x, ρ x ^ 2 ≤ K) [IsProbabilityMeasure (volume.withDensity ρ)] (s t : ℝ) (hst : s ≤ t) :
    gapCdf (volume.withDensity ρ) t - gapCdf (volume.withDensity ρ) s ≤ 2 * K * (t - s) := by
  set ν := volume.withDensity ρ with hν
  have hsub : {z : ℝ × ℝ | z.2 ≤ s + z.1} ⊆ {z | z.2 ≤ t + z.1} := fun z hz => by
    have h : z.2 ≤ s + z.1 := hz
    show z.2 ≤ t + z.1
    linarith
  have hms : MeasurableSet ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1}) :=
    (measurableSet_gap t).diff (measurableSet_gap s)
  have hd : gapCdf ν t - gapCdf ν s
      = (ν.prod ν).real ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1}) :=
    (measureReal_sdiff hsub (measurableSet_gap s)).symm
  have hslice : ∀ x, ν (Prod.mk x ⁻¹' ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1}))
      = ∫⁻ y in Set.Ioc s t, ρ (x + y) := by
    intro x
    have h1 : Prod.mk x ⁻¹' ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1})
        = Set.Ioc (s + x) (t + x) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, not_le, Set.mem_Ioc]
      exact and_comm
    rw [h1, hν, withDensity_apply _ measurableSet_Ioc,
      ← (measurePreserving_add_left volume x).setLIntegral_comp_preimage measurableSet_Ioc hρ]
    congr 2
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have hprod : (ν.prod ν) ({z : ℝ × ℝ | z.2 ≤ t + z.1} \ {z | z.2 ≤ s + z.1})
      ≤ ENNReal.ofReal (2 * K * (t - s)) := by
    rw [Measure.prod_apply hms]
    simp_rw [hslice]
    have hm2 : Measurable fun z : ℝ × ℝ => ρ (z.1 + z.2) := hρ.comp (by fun_prop)
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hρ (hm2.lintegral_prod_right')]
    calc ∫⁻ x, (ρ * fun x => ∫⁻ y in Set.Ioc s t, ρ (x + y)) x
        = ∫⁻ x, ∫⁻ y in Set.Ioc s t, ρ x * ρ (x + y) := by
          refine lintegral_congr fun x => ?_
          rw [Pi.mul_apply]
          exact (lintegral_const_mul _ (hm2.comp measurable_prodMk_left)).symm
      _ = ∫⁻ y in Set.Ioc s t, ∫⁻ x, ρ x * ρ (x + y) :=
          lintegral_lintegral_swap ((hρ.comp measurable_fst).mul hm2).aemeasurable
      _ ≤ ∫⁻ y in Set.Ioc s t, 2 * K := by
          refine lintegral_mono fun y => ?_
          calc ∫⁻ x, ρ x * ρ (x + y) ≤ ∫⁻ x, (ρ x ^ 2 + ρ (x + y) ^ 2) := by
                refine lintegral_mono fun x => ?_
                rcases le_total (ρ x) (ρ (x + y)) with h | h
                · calc ρ x * ρ (x + y) ≤ ρ (x + y) ^ 2 := by rw [sq]; gcongr
                    _ ≤ _ := le_add_self
                · calc ρ x * ρ (x + y) ≤ ρ x ^ 2 := by rw [sq]; gcongr
                    _ ≤ _ := le_self_add
            _ = (∫⁻ x, ρ x ^ 2) + ∫⁻ x, ρ (x + y) ^ 2 := lintegral_add_left (hρ.pow_const 2) _
            _ = (∫⁻ x, ρ x ^ 2) + ∫⁻ x, ρ x ^ 2 := by
                rw [lintegral_add_right_eq_self (fun x => ρ x ^ 2) y]
            _ ≤ K + K := add_le_add hK hK
            _ = 2 * K := (two_mul _).symm
      _ = ENNReal.ofReal (2 * K * (t - s)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [hd, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 hst)) hprod

/-! ### Two debt levels against three -/

section

variable {ρ : ℝ → ℝ≥0∞} [IsProbabilityMeasure (volume.withDensity ρ)]
  [(volume.withDensity ρ).IsOpenPosMeasure]

omit [IsProbabilityMeasure (volume.withDensity ρ)] [(volume.withDensity ρ).IsOpenPosMeasure] in
lemma density_noAtoms (a : ℝ) : (volume.withDensity ρ) {a} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton a)

lemma density_locLip (hρ : Measurable ρ) (hK : ∫⁻ x, ρ x ^ 2 ≠ ∞) :
    LocLip (pairOdds (volume.withDensity ρ)) :=
  pairOdds_locLip _ (K := 2 * (∫⁻ x, ρ x ^ 2).toNNReal) (by positivity)
    (gapCdf_lipschitz hρ (ENNReal.coe_toNNReal hK).ge)

/-- **The static conjecture with two debt levels.** Independent shocks with any square integrable
density of full support. For given continuation values the auction has exactly one equilibrium for
all small CRRA coefficients. -/
theorem static_pair_iid (E : Economy (Fin 2) X S) (hρ : Measurable ρ) (hK : ∫⁻ x, ρ x ^ 2 ≠ ∞)
    (hpos : ∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃! e : (Fin 2 → ℝ) × (X → Fin 2 → ℝ),
      IsEquilibrium E (choiceLaw (Measure.pi fun _ : Fin 2 => volume.withDensity ρ)) (crra γ)
        e.1 e.2 := by
  obtain ⟨lo, hi, h0, _, hC⟩ := E.exists_cons_interval hpos
  exact OR01.existsUnique_pair E (ratioLaw_pair _ density_noAtoms) (density_locLip hρ hK)
    (crra_linearLimit h0) hC

/-- **Two periods, endogenous default, two debt levels.** Under the same assumption on the shocks an
equilibrium exists and is unique for all small CRRA coefficients. -/
theorem endogenous_pair_iid {T : TwoPeriod (Fin 2) X S} (hT : T.Regular) (hρ : Measurable ρ)
    (hK : ∫⁻ x, ρ x ^ 2 ≠ ∞) :
    SmallRiskUnique T (Measure.pi fun _ : Fin 2 => volume.withDensity ρ) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ∃ (d : S → Fin 2 → Bool) (q : Quotes (Fin 2))
          (o : X → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
          T.Equilibrium (Measure.pi fun _ : Fin 2 => volume.withDensity ρ) (crra γ) d q o := by
  obtain ⟨a, b, ha, h1, h2, h3⟩ := hT.exists_interval
  have hR := ratioLaw_pair (volume.withDensity ρ) density_noAtoms
  obtain ⟨ε, hε, h⟩ := T.unique_of_grid (noTies_pi _ density_noAtoms) hR.pos
    (crra_linearLimit (b := b) ha) h1 h2 hT.no_tie
    (T.existsUnique_pair hR (density_locLip hρ hK) (crra_linearLimit ha) h3 h1 h2)
  exact ⟨⟨ε, hε, fun γ g0 g1 => (h γ g0 g1).2⟩, ⟨ε, hε, fun γ g0 g1 => (h γ g0 g1).1⟩⟩

end

/-- **Three debt levels are the smallest number for a failure.** Independent normal shocks. Every
regular two-period economy with two debt levels has a unique equilibrium for small CRRA
coefficients. Some regular economy with three debt levels has not. -/
theorem normal_two_versus_three (m : ℝ) {σ2 : ℝ≥0} (hσ : σ2 ≠ 0) {β δ : ℝ} (hβ : 0 < β)
    (hβδ : β < δ) :
    (∀ (X S : Type) [Fintype X] [Fintype S] (T : TwoPeriod (Fin 2) X S), T.Regular →
      SmallRiskUnique T (Measure.pi fun _ : Fin 2 => gaussianReal m σ2)) ∧
    ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.Regular ∧
      ¬ SmallRiskUnique T (Measure.pi fun _ : Fin 3 => gaussianReal m σ2) := by
  have hn : NullSingletonClass (gaussianReal m σ2) := nullSingletonClass_gaussianReal hσ
  have ho : (gaussianReal m σ2).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' m hσ).isOpenPosMeasure
  constructor
  · intro X S _ _ T hT
    have hd : gaussianReal m σ2 = volume.withDensity (gaussianPDF m σ2) :=
      gaussianReal_of_var_ne_zero m hσ
    have i1 : IsProbabilityMeasure (volume.withDensity (gaussianPDF m σ2)) := by
      rw [← hd]; infer_instance
    have i2 : (volume.withDensity (gaussianPDF m σ2)).IsOpenPosMeasure := by rw [← hd]; exact ho
    have hK : ∫⁻ x, gaussianPDF m σ2 x ^ 2 ≠ ∞ := by
      set c := ENNReal.ofReal (√(2 * Real.pi * σ2))⁻¹ with hc
      have hle : ∀ x, gaussianPDF m σ2 x ≤ c := fun x => by
        rw [gaussianPDF, hc, gaussianPDFReal]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      have h1 : ∫⁻ x, gaussianPDF m σ2 x ^ 2 ≤ c * 1 := by
        rw [← lintegral_gaussianPDF_eq_one m hσ, ← lintegral_const_mul _ (measurable_gaussianPDF m σ2)]
        refine lintegral_mono fun x => ?_
        rw [sq]; exact mul_le_mul_left (hle x) _
      exact (h1.trans_lt (by rw [mul_one]; exact ENNReal.ofReal_lt_top)).ne
    rw [hd]
    exact (endogenous_pair_iid hT (measurable_gaussianPDF m σ2) hK).1
  · have hp : IsProbabilityMeasure (iid (gaussianReal m σ2)) := by unfold iid; infer_instance
    exact not_smallRiskUnique (noTies_pi _ fun a => measure_singleton a)
      (iid_exchangeable (gaussianReal m σ2))
      (lightTail_not_logit _ fun a => integrable_exp_mul_gaussianReal a) hβ hβδ

end OR02
