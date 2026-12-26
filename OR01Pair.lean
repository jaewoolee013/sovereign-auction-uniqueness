import OR01Ratio

/-!
# O-R01, two debt levels under the likelihood ratio assumption

With two debt levels the likelihood ratio assumption does not force logit. The conjecture holds when
`f` is locally Lipschitz, for instance continuously differentiable. Together with `RatioLaw.eq_logit`
this settles the assumption of Section 4.2 for every debt grid.
-/

open Finset

namespace OR01

variable {X S : Type*} [Fintype X] [Fintype S]

/-- `f` is Lipschitz on every bounded interval. -/
def LocLip (f : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, |s| ≤ M → |t| ≤ M → |f s - f t| ≤ L * |s - t|

lemma locLip_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : LocLip f := by
  intro M
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-M) M)
    ((hf.continuous_deriv le_rfl).continuousOn)
  refine ⟨|L|, abs_nonneg _, fun s t hs ht => ?_⟩
  have := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun x _ => (hf.differentiable one_ne_zero) x) (fun x hx => (hL x hx).trans (le_abs_self L))
    (abs_le.1 ht) (abs_le.1 hs)
  simpa [Real.norm_eq_abs] using this

namespace Economy

variable {E : Economy (Fin 2) X S} {P : ChoiceLaw (Fin 2)} {f : ℝ → ℝ}

lemma ratio_pos (hP : RatioLaw P f) (t : ℝ) : 0 < f t := by
  have := hP.ratio ![0, t] 1 0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at this
  rw [← this]; exact div_pos (hP.pos _ _) (hP.pos _ _)

lemma prob_high (hP : RatioLaw P f) (v : Fin 2 → ℝ) : P v 1 = 1 - 1 / (1 + f (v 1 - v 0)) := by
  have h1 := hP.ratio v 1 0
  have h2 := hP.sum_one v
  rw [Fin.sum_univ_two] at h2
  have h3 := hP.pos v 0
  have h4 := ratio_pos hP (v 1 - v 0)
  rw [div_eq_iff h3.ne'] at h1
  have h5 : P v 0 * (1 + f (v 1 - v 0)) = 1 := by rw [mul_add, mul_one, mul_comm (P v 0), ← h1]; exact h2
  have h6 : P v 0 = 1 / (1 + f (v 1 - v 0)) := by rw [eq_div_iff (by linarith)]; exact h5
  linarith

lemma prob_high_lip (hP : RatioLaw P f) (v v' : Fin 2 → ℝ) :
    |P v' 1 - P v 1| ≤ |f (v' 1 - v' 0) - f (v 1 - v 0)| := by
  rw [prob_high hP, prob_high hP]
  set a := f (v' 1 - v' 0) with ha
  set b := f (v 1 - v 0) with hb
  have a0 : 0 < a := ratio_pos hP _
  have b0 : 0 < b := ratio_pos hP _
  have e : 1 - 1 / (1 + a) - (1 - 1 / (1 + b)) = (a - b) / ((1 + a) * (1 + b)) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < (1 + a) * (1 + b))]
  refine div_le_self (abs_nonneg _) ?_
  nlinarith

lemma accept_inner {k : Fin 2} (h : k ∈ E.inner) : E.accept k = univ := by
  simp only [inner, mem_filter, mem_univ, true_and] at h
  obtain ⟨j, hj, hne⟩ := h
  have hk := E.self_mem_accept k
  ext i
  simp only [mem_univ, iff_true]
  by_cases hi : i = k
  · rw [hi]; exact hk
  · have : i = j := by omega
    rw [this]; exact hj

lemma bidMap_pinned (hP : ∀ v j, 0 < P v j) {u : ℝ → ℝ} (p : Fin 2 → ℝ) {k : Fin 2}
    (hk : k ∉ E.inner) : E.bidMap P u p k = E.δ * E.EQ k := by
  have h1 : ∀ z ∈ (univ : Finset X) ×ˢ E.accept k, E.δ * E.EQ z.2 = E.δ * E.EQ k := by
    intro z hz
    rw [E.accept_of_not_inner hk, mem_product, mem_singleton] at hz
    rw [hz.2]
  have h2 : 0 < ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight P u p z :=
    sum_pos (fun z _ => E.weight_pos hP u p z) (E.prod_nonempty k)
  unfold bidMap avg
  have h3 : ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight P u p z * (E.δ * E.EQ z.2)
      = (E.δ * E.EQ k) * ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight P u p z := by
    rw [mul_sum]
    exact sum_congr rfl fun z hz => by rw [h1 z hz, mul_comm]
  rw [h3, mul_div_assoc, div_self h2.ne', mul_one]

lemma bidMap_inner (hP : RatioLaw P f) {u : ℝ → ℝ} (p : Fin 2 → ℝ) {k : Fin 2} (hk : k ∈ E.inner) :
    E.bidMap P u p k = E.δ * E.EQ 0
      + (E.δ * E.EQ 1 - E.δ * E.EQ 0) * ∑ x, E.μ x * P (E.val u p x) 1 := by
  have h2 := fun v => (Fin.sum_univ_two (fun j => P v j)).symm.trans (hP.sum_one v)
  unfold bidMap avg weight
  rw [accept_inner hk, sum_product, sum_product]
  simp only [Fin.sum_univ_two]
  have d : ∑ x, (E.μ x * P (E.val u p x) 0 + E.μ x * P (E.val u p x) 1) = 1 := by
    rw [← E.μ_sum]
    exact sum_congr rfl fun x _ => by rw [← mul_add, h2, mul_one]
  rw [d, div_one]
  have h4 : E.δ * E.EQ 0 = ∑ x, E.μ x * (E.δ * E.EQ 0) := by rw [← sum_mul, E.μ_sum, one_mul]
  have h5 : E.δ * E.EQ 0 + (E.δ * E.EQ 1 - E.δ * E.EQ 0) * ∑ x, E.μ x * P (E.val u p x) 1
      = ∑ x, (E.μ x * (E.δ * E.EQ 0)
        + (E.δ * E.EQ 1 - E.δ * E.EQ 0) * (E.μ x * P (E.val u p x) 1)) := by
    rw [sum_add_distrib, ← h4, ← mul_sum]
  rw [h5]
  refine sum_congr rfl fun x _ => ?_
  have h3 : P (E.val u p x) 0 = 1 - P (E.val u p x) 1 := by linarith [h2 (E.val u p x)]
  rw [h3]; ring

/-- When the pinned bids agree, both debt levels see the same change of revenue. -/
lemma revenue_common {p p' : Fin 2 → ℝ} (h : ∀ k, k ∉ E.inner → p' k = p k) :
    E.revenue p' 1 - E.revenue p 1 = E.revenue p' 0 - E.revenue p 0 := by
  rw [revenue_sub, revenue_sub]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ E.inner
  · rw [accept_inner hk]; simp
  · rw [h k hk]; simp

lemma bidMap_pair_lip (hP : RatioLaw P f) {u : ℝ → ℝ} {m η D M L : ℝ} {C : Set ℝ} (hη : 0 ≤ η)
    (hL0 : 0 ≤ L) (hu : NearLinear u m η C) (hQ : |E.δ * E.EQ 1 - E.δ * E.EQ 0| ≤ D)
    (hL : ∀ s t : ℝ, |s| ≤ M → |t| ≤ M → |f s - f t| ≤ L * |s - t|) {p p' : Fin 2 → ℝ}
    (hC : ∀ x j, E.cons p x j ∈ C) (hC' : ∀ x j, E.cons p' x j ∈ C)
    (hM : ∀ x, |E.val u p x 1 - E.val u p x 0| ≤ M) (hM' : ∀ x, |E.val u p' x 1 - E.val u p' x 0| ≤ M)
    (h : ∀ k, k ∉ E.inner → p' k = p k) (k : Fin 2) :
    |E.bidMap P u p' k - E.bidMap P u p k| ≤ D * L * (2 * η * E.size) * dist p' p := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hQ
  have hs := E.size_nonneg
  by_cases hk : k ∈ E.inner
  · rw [bidMap_inner hP p' hk, bidMap_inner hP p hk]
    have e : ∀ a b c d : ℝ, a + b * c - (a + b * d) = b * (c - d) := fun a b c d => by ring
    rw [e, ← sum_sub_distrib, abs_mul]
    have hrev : ∀ j, |E.revenue p' j - E.revenue p j| ≤ E.size * dist p' p := fun j => by
      refine (E.abs_revenue_sub_le p p' j).trans ?_
      unfold size
      rw [sum_mul]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.dist_eq]; exact dist_le_pi_dist p' p i
    have hb : ∀ x, |P (E.val u p' x) 1 - P (E.val u p x) 1| ≤ L * (2 * η * E.size) * dist p' p := by
      intro x
      refine (prob_high_lip hP _ _).trans ((hL _ _ (hM' x) (hM x)).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL0
      have c1 := hu _ (hC' x 1) _ (hC x 1)
      have c0 := hu _ (hC' x 0) _ (hC x 0)
      have d1 : E.cons p' x 1 - E.cons p x 1 = E.revenue p' 1 - E.revenue p 1 := by unfold cons; ring
      have d0 : E.cons p' x 0 - E.cons p x 0 = E.revenue p' 0 - E.revenue p 0 := by unfold cons; ring
      rw [d1] at c1; rw [d0] at c0
      have r1 := mul_le_mul_of_nonneg_left (hrev 1) hη
      have r0 := mul_le_mul_of_nonneg_left (hrev 0) hη
      have hc := revenue_common h
      have e2 : E.val u p' x 1 - E.val u p' x 0 - (E.val u p x 1 - E.val u p x 0)
          = (bend u m (E.cons p' x 1) - bend u m (E.cons p x 1))
            - (bend u m (E.cons p' x 0) - bend u m (E.cons p x 0)) := by
        rw [val_eq u m p' x 1, val_eq u m p' x 0, val_eq u m p x 1, val_eq u m p x 0]
        linear_combination m * hc
      rw [e2]
      refine (abs_sub _ _).trans ?_
      linarith
    have hsum : |∑ x, (E.μ x * P (E.val u p' x) 1 - E.μ x * P (E.val u p x) 1)|
        ≤ L * (2 * η * E.size) * dist p' p := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x, |E.μ x * P (E.val u p' x) 1 - E.μ x * P (E.val u p x) 1|
          ≤ ∑ x, E.μ x * (L * (2 * η * E.size) * dist p' p) := sum_le_sum fun x _ => by
            rw [← mul_sub, abs_mul, abs_of_pos (E.μ_pos x)]
            exact mul_le_mul_of_nonneg_left (hb x) (E.μ_pos x).le
        _ = _ := by rw [← sum_mul, E.μ_sum, one_mul]
    calc _ ≤ D * (L * (2 * η * E.size) * dist p' p) :=
          mul_le_mul hQ hsum (abs_nonneg _) hD
      _ = _ := by ring
  · rw [bidMap_pinned hP.pos p' hk, bidMap_pinned hP.pos p hk, sub_self, abs_zero]
    positivity

end Economy

open Economy

/-- **The conjecture with two debt levels.** Likelihood ratio assumption with a locally Lipschitz
`f`, any distribution of spending, any family of utility functions that becomes linear. -/
theorem existsUnique_pair (E : Economy (Fin 2) X S) {P : ChoiceLaw (Fin 2)} {f : ℝ → ℝ}
    (hP : RatioLaw P f) (hf : LocLip f) {m : ℝ} {U : ℝ → ℝ → ℝ} {C : Set ℝ} (hU : LinearLimit U m C)
    (hC : ∀ p ∈ E.priceBox, ∀ x j, E.cons p x j ∈ C) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (Fin 2 → ℝ) × (X → Fin 2 → ℝ), IsEquilibrium E P (U γ) e.1 e.2 := by
  obtain ⟨l, Δ, hΔ, hQ, hbox⟩ := E.exists_box
  have hs := E.size_nonneg
  set D := |E.δ * E.EQ 1 - E.δ * E.EQ 0| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  -- a bound for the gap between the two values, uniform in small risk aversion
  set R := (|l| + |l + Δ|) * E.size with hR
  have hR0 : 0 ≤ R := by positivity
  set M := |m| * (2 * R) + 2 * R + |E.β * E.EV 1 - E.β * E.EV 0| with hM
  obtain ⟨L, hL0, hL⟩ := hf M
  have hrev : ∀ p ∈ E.priceBox, ∀ j, |E.revenue p j| ≤ R := by
    intro p hp j
    rw [← hbox] at hp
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
  obtain ⟨ε, hε, h⟩ := hU (1 / (A + 1)) (by positivity)
  refine ⟨ε, hε, fun γ h0 h1 => ?_⟩
  have hN := h γ h0 h1
  set η := 1 / (A + 1) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hval : ∀ p ∈ E.priceBox, ∀ x, |E.val (U γ) p x 1 - E.val (U γ) p x 0| ≤ M := by
    intro p hp x
    have c1 := hN _ (hC p hp x 1) _ (hC p hp x 0)
    have d1 : E.cons p x 1 - E.cons p x 0 = E.revenue p 1 - E.revenue p 0 := by unfold Economy.cons; ring
    rw [d1] at c1
    have r1 := hrev p hp 1
    have r0 := hrev p hp 0
    have r2 : |E.revenue p 1 - E.revenue p 0| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
    have e2 : E.val (U γ) p x 1 - E.val (U γ) p x 0 = m * (E.revenue p 1 - E.revenue p 0)
        + (bend (U γ) m (E.cons p x 1) - bend (U γ) m (E.cons p x 0))
        + (E.β * E.EV 1 - E.β * E.EV 0) := by
      rw [val_eq (U γ) m p x 1, val_eq (U γ) m p x 0]; ring
    rw [e2]
    refine (abs_add_three _ _ _).trans ?_
    have t1 : |m * (E.revenue p 1 - E.revenue p 0)| ≤ |m| * (2 * R) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left r2 (abs_nonneg _)
    have t2 : η * |E.revenue p 1 - E.revenue p 0| ≤ 2 * R :=
      (mul_le_mul hη1 r2 (abs_nonneg _) zero_le_one).trans (by linarith)
    linarith
  set K : Set (Fin 2 → ℝ) := {p ∈ E.priceBox | ∀ k, k ∉ E.inner → p k = E.δ * E.EQ k} with hK
  have hmaps : ∀ p, E.bidMap P (U γ) p ∈ K := fun p =>
    ⟨by rw [← hbox]; exact E.bidMap_mem_box hP.pos _ p hQ, fun k hk => bidMap_pinned hP.pos p hk⟩
  have hc1 : A * η < 1 := by
    rw [hη, mul_one_div, div_lt_one (by positivity)]; linarith
  have hlip : ∀ p ∈ K, ∀ p' ∈ K,
      dist (E.bidMap P (U γ) p') (E.bidMap P (U γ) p) ≤ A * η * dist p' p := by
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
      have : K = E.priceBox ∩ ⋂ k, {p | k ∉ E.inner → p k = E.δ * E.EQ k} := by
        ext p
        simp only [hK, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [this]
      refine IsClosed.inter ?_ (isClosed_iInter fun k => ?_)
      · rw [← hbox]; exact isClosed_set_pi fun _ _ => isClosed_Icc
      · by_cases hk : k ∈ E.inner
        · simp [hk]
        · simp only [hk, not_false_eq_true, true_implies]
          exact isClosed_eq (continuous_apply k) continuous_const
    exact h1.isComplete
  have hmt : Set.MapsTo (E.bidMap P (U γ)) K K := fun p _ => hmaps p
  have hcon : ContractingWith ⟨A * η, by positivity⟩ (hmt.restrict _ K K) := by
    refine ⟨NNReal.coe_lt_coe.1 hc1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    exact hlip b.1 b.2 a.1 a.2
  obtain ⟨p, hpK, hfix, -⟩ := hcon.exists_fixedPoint' hKc hmt (hmaps 0) (edist_ne_top _ _)
  have hfix' : E.bidMap P (U γ) p = p := hfix
  refine ⟨(p, fun x j => P (E.val (U γ) p x) j),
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

/-- Two debt levels, CRRA. -/
theorem conjecture_pair_crra (E : Economy (Fin 2) X S) {P : ChoiceLaw (Fin 2)} {f : ℝ → ℝ}
    (hP : RatioLaw P f) (hf : ContDiff ℝ 1 f) (hpos : ∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (Fin 2 → ℝ) × (X → Fin 2 → ℝ), IsEquilibrium E P (crra γ) e.1 e.2 := by
  obtain ⟨lo, hi, h0, _, hC⟩ := E.exists_cons_interval hpos
  exact existsUnique_pair E hP (locLip_of_contDiff hf) (crra_linearLimit h0) hC

/-- Two debt levels, CARA. -/
theorem conjecture_pair_cara (E : Economy (Fin 2) X S) {P : ChoiceLaw (Fin 2)} {f : ℝ → ℝ}
    (hP : RatioLaw P f) (hf : ContDiff ℝ 1 f) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (Fin 2 → ℝ) × (X → Fin 2 → ℝ), IsEquilibrium E P (cara γ) e.1 e.2 := by
  obtain ⟨a, b, hC⟩ := E.exists_cons_bound
  exact existsUnique_pair E hP (locLip_of_contDiff hf) (cara_linearLimit a b) hC

lemma RatioLaw.eq_logit_one {P : ChoiceLaw (Fin 1)} {f : ℝ → ℝ} (hP : RatioLaw P f) :
    P = logit 0 := by
  funext v j
  have h1 := hP.sum_one v
  have h2 : ∑ i, logit 0 v i = 1 := by
    unfold logit
    simp
  rw [Fin.sum_univ_one] at h1 h2
  rw [Fin.eq_zero j, h1, h2]

/-- **The conjecture under the assumption of Section 4.2, CRRA, every debt grid.** The choice
probabilities have ratios given by a continuously differentiable `f`; consumption is positive at
every bid schedule in the price box. -/
theorem conjecture_crra {N : ℕ} [NeZero N] (E : Economy (Fin N) X S) {P : ChoiceLaw (Fin N)}
    {f : ℝ → ℝ} (hP : RatioLaw P f) (hf : ContDiff ℝ 1 f)
    (hpos : ∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (Fin N → ℝ) × (X → Fin N → ℝ), IsEquilibrium E P (crra γ) e.1 e.2 := by
  have h0 := NeZero.ne N
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with h | h | h
  · subst h
    rw [hP.eq_logit_one]
    exact crra_existsUnique E le_rfl hpos
  · subst h
    exact conjecture_pair_crra E hP hf hpos
  · exact conjecture_ratio_crra E (by simpa using h) hP hpos

/-- The same for CARA utility. -/
theorem conjecture_cara {N : ℕ} [NeZero N] (E : Economy (Fin N) X S) {P : ChoiceLaw (Fin N)}
    {f : ℝ → ℝ} (hP : RatioLaw P f) (hf : ContDiff ℝ 1 f) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! e : (Fin N → ℝ) × (X → Fin N → ℝ), IsEquilibrium E P (cara γ) e.1 e.2 := by
  have h0 := NeZero.ne N
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with h | h | h
  · subst h
    rw [hP.eq_logit_one]
    exact cara_existsUnique E le_rfl
  · subst h
    exact conjecture_pair_cara E hP hf
  · exact conjecture_ratio_cara E (by simpa using h) hP

end OR01
