import OR01Pair

/-!
# O-R01, any preference shocks, stakes small relative to noise

The likelihood ratio assumption is dropped. If log choice probabilities are Lipschitz in values with
constant `Λ` and utility is Lipschitz with constant `M`, both on the relevant range, then
`Λ * M * D * size < 2` gives exactly one equilibrium, whatever the curvature of utility.
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

open Economy

/-- **Uniqueness with general preference shocks.** -/
theorem existsUnique_general_noise [Nonempty ι] (E : Economy ι X S) {P : ChoiceLaw ι}
    (hP : ∀ v j, 0 < P v j) {u : ℝ → ℝ} {Λ M D : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hQ : ∀ i j, E.δ * E.EQ i - E.δ * E.EQ j ≤ D)
    (hu : ∀ p ∈ E.priceBox, ∀ p' ∈ E.priceBox, ∀ x j,
      |u (E.cons p' x j) - u (E.cons p x j)| ≤ M * |E.cons p' x j - E.cons p x j|)
    (hlog : ∀ p ∈ E.priceBox, ∀ p' ∈ E.priceBox, ∀ x j,
      |Real.log (P (E.val u p' x) j) - Real.log (P (E.val u p x) j)|
        ≤ Λ * dist (E.val u p' x) (E.val u p x))
    (hsmall : Λ * M * D * E.size < 2) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E P u e.1 e.2 := by
  obtain ⟨l, Δ, hΔ, hQ', hbox⟩ := E.exists_box
  have hs := E.size_nonneg
  have hD : 0 ≤ D := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hQ i i
    linarith
  have hmaps : ∀ p, E.bidMap P u p ∈ E.priceBox := fun p => by
    rw [← hbox]; exact E.bidMap_mem_box hP _ p hQ'
  set c := D * (2 * (Λ * (M * E.size))) / 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by rw [hc]; nlinarith
  have hval : ∀ p ∈ E.priceBox, ∀ p' ∈ E.priceBox, ∀ x,
      dist (E.val u p' x) (E.val u p x) ≤ M * E.size * dist p' p := by
    intro p hp p' hp' x
    rw [dist_pi_le_iff (by positivity)]
    intro j
    rw [Real.dist_eq]
    have e1 : E.val u p' x j - E.val u p x j = u (E.cons p' x j) - u (E.cons p x j) := by
      unfold Economy.val; ring
    have e2 : E.cons p' x j - E.cons p x j = E.revenue p' j - E.revenue p j := by
      unfold Economy.cons; ring
    rw [e1, mul_assoc]
    refine (hu p hp p' hp' x j).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [e2]
    refine (E.abs_revenue_sub_le p p' j).trans ?_
    unfold size
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.dist_eq]; exact dist_le_pi_dist p' p i
  have hlip : ∀ p ∈ E.priceBox, ∀ p' ∈ E.priceBox,
      dist (E.bidMap P u p') (E.bidMap P u p) ≤ c * dist p' p := by
    intro p hp p' hp'
    rw [dist_pi_le_iff (by positivity)]
    intro k
    rw [Real.dist_eq]
    set r : X × ι → ℝ := fun z =>
      Real.log (P (E.val u p' z.1) z.2) - Real.log (P (E.val u p z.1) z.2) with hr
    have hb : ∀ z, |r z| ≤ Λ * (M * E.size * dist p' p) := fun z =>
      (hlog p hp p' hp' z.1 z.2).trans (mul_le_mul_of_nonneg_left (hval p hp p' hp' z.1) hΛ)
    have hw : ∀ z, E.weight P u p' z = E.weight P u p z * Real.exp (r z) := fun z => by
      unfold weight
      rw [hr]
      simp only
      rw [Real.exp_sub, Real.exp_log (hP _ _), Real.exp_log (hP _ _)]
      have := (hP (E.val u p z.1) z.2).ne'
      field_simp
    have h1 := avg_lip (E.prod_nonempty k) (E.weight P u p) (fun z => E.δ * E.EQ z.2) r
      (fun z _ => E.weight_pos hP u p z) (fun z _ z' _ => hQ z.2 z'.2)
      (W := 2 * (Λ * (M * E.size * dist p' p))) (fun z _ z' _ => by
        have a := (abs_le.1 (hb z)).2
        have b := (abs_le.1 (hb z')).1
        linarith)
    have h2 : E.bidMap P u p' k = avg (univ ×ˢ E.accept k)
        (fun i => E.weight P u p i * Real.exp (r i)) (fun z => E.δ * E.EQ z.2) := by
      unfold bidMap
      congr 1
      funext z
      exact hw z
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    rw [hc]; ring
  have hKc : IsComplete E.priceBox := by
    rw [← hbox]; exact (isClosed_set_pi fun _ _ => isClosed_Icc).isComplete
  have hmt : Set.MapsTo (E.bidMap P u) E.priceBox E.priceBox := fun p _ => hmaps p
  have hcon : ContractingWith ⟨c, hc0⟩ (hmt.restrict _ _ _) :=
    ⟨NNReal.coe_lt_coe.1 hc1, LipschitzWith.of_dist_le_mul fun a b => hlip b.1 b.2 a.1 a.2⟩
  obtain ⟨p, hpK, hfix, -⟩ := hcon.exists_fixedPoint' hKc hmt (hmaps 0) (edist_ne_top _ _)
  have hfix' : E.bidMap P u p = p := hfix
  refine ⟨(p, fun x j => P (E.val u p x) j),
    (E.isEquilibrium_iff hP _ _ _).2 ⟨hfix'.symm, rfl⟩, ?_⟩
  rintro ⟨q, π⟩ hq
  obtain ⟨hq1, hq2⟩ := (E.isEquilibrium_iff hP _ _ _).1 hq
  simp only at hq1 hq2
  have hqK : q ∈ E.priceBox := by rw [hq1]; exact hmaps q
  have h2 := hlip p hpK q hqK
  rw [← hq1, hfix'] at h2
  have h3 : dist q p = 0 := by
    have := dist_nonneg (x := q) (y := p)
    nlinarith
  have hqp : q = p := dist_eq_zero.1 h3
  rw [Prod.mk.injEq]
  exact ⟨hqp, by rw [hq2, hqp]⟩

omit [LinearOrder ι] in
/-- Log choice probabilities under logit are Lipschitz with constant `2 κ`, so the theorem is not
vacuous. -/
theorem logit_log_lipschitz [Nonempty ι] {κ : ℝ} (hκ : 0 ≤ κ) (v v' : ι → ℝ) (j : ι) :
    |Real.log (logit κ v' j) - Real.log (logit κ v j)| ≤ 2 * κ * dist v' v := by
  have hz : ∀ w : ι → ℝ, 0 < ∑ i, Real.exp (κ * w i) := fun w =>
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have key : ∀ w w' : ι → ℝ, Real.log (∑ i, Real.exp (κ * w' i))
      ≤ Real.log (∑ i, Real.exp (κ * w i)) + κ * dist w' w := by
    intro w w'
    rw [← Real.log_exp (κ * dist w' w), ← Real.log_mul (hz w).ne' (Real.exp_pos _).ne']
    refine Real.log_le_log (hz w') ?_
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : w' i - w i ≤ dist w' w :=
      (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist w' w i))
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ]
  have e : ∀ w, Real.log (logit κ w j) = κ * w j - Real.log (∑ i, Real.exp (κ * w i)) := fun w => by
    unfold logit
    rw [Real.log_div (Real.exp_pos _).ne' (hz w).ne', Real.log_exp]
  have h1 := key v v'
  have h2 := key v' v
  rw [dist_comm] at h2
  have h3 : |v' j - v j| ≤ dist v' v := by rw [← Real.dist_eq]; exact dist_le_pi_dist v' v j
  have h4 := mul_le_mul_of_nonneg_left (abs_le.1 h3).2 hκ
  have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 hκ
  rw [e, e, abs_le]
  constructor <;> linarith

end OR01
