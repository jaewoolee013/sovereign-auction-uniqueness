import OR03GridFullDefs
import OR03Grid
import OR02SmoothSource

/-!
# Converting the realized choice law to executable bids

The first lemma is adapted from OR02Bridge.grid_to_source. Atoms need not
satisfy global NoTies. Here only the actual optimal selections need to induce
the specified law. The later lemmas sum conditional zero profits over lots.
-/
open MeasureTheory Finset OR01 OR02
namespace OR03.Full
noncomputable section

section
variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

theorem selected [Nonempty ι] {E : Economy ι X S} {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] {u : ℝ → ℝ} {p : ι → ℝ} {π : X → ι → ℝ} {P : ChoiceLaw ι}
    (H : IsEquilibrium E P u p π) (hord : PriceOrder E p)
    (Hsel : ∀ x (J : (ι → ℝ) → ι), (∀ (ε : ι → ℝ) i, E.val u p x i + ε i ≤ E.val u p x (J ε) + ε (J ε)) →
      (∀ j, MeasurableSet {ε | J ε = j}) → ∀ j, M.real {ε | J ε = j} = π x j) :
    ∃ (q : Quotes ι) (o : X → (ι → ℝ) → Outcome ι ι),
      SourceEquilibrium E M u q o ∧ Quoted E q p ∧ law M o = π := by
  classical
  set q := gridQuotes E p with hq
  have hquoted : Quoted E q p := gridQuotes_quoted hord
  have c1 := gridQuotes_covers_bid E p
  have c2 := gridQuotes_covers_ask E p
  choose O hO hOd using exists_feasible c1 c2
  choose J hJ hJm using fun x => exists_best (E.val u p x)
  have hpay : ∀ x ε o', Feasible E q o' → payoff E u q x ε o' = E.val u p x o'.debt + ε o'.debt :=
    fun x ε o' ho' => by
      unfold payoff Economy.val Economy.cons; rw [cash_eq_revenue hquoted ho']
  have hlaw : law M (fun x ε => O (J x ε)) = π := by
    funext x j
    unfold law
    simp only [hOd]
    exact Hsel x (J x) (hJ x) (hJm x) j
  have hm : ∀ x j, MeasurableSet {ε | (O (J x ε)).debt = j} := fun x j => by
    simp only [hOd]; exact hJm x j
  have hl : ∀ x j, M.real {ε | (O (J x ε)).debt = j} = π x j := fun x j => by rw [← hlaw]; rfl
  refine ⟨q, fun x ε => O (J x ε), ⟨c1, c2, hm, fun x ε => hO _, fun x ε o' ho' => ?_,
    fun i c hc => ?_, fun i c hc => ?_⟩, hquoted, hlaw⟩
  · rw [hpay x ε o' ho', hpay x ε _ (hO _), hOd]
    exact hJ x ε _
  · have h0 : 0 < i := (Book.above_nonneg c).trans_lt hc.1
    by_cases hj : ∃ j, i ≤ E.debt j - E.resid
    · obtain ⟨k, hk, h1, h2⟩ := unit_in_issue E h0 _ hj.choose_spec
      have hev : ∀ x, {ε | i ≤ E.debt (O (J x ε)).debt - E.resid}
          = {ε | (O (J x ε)).debt ∈ E.accept k} := fun x =>
        Set.ext fun ε => event_issue E hk h1 h2 _
      rw [hc.unique ((hquoted k i h1 h2).1 hk)]
      simp only [hev, real_mem M (fun ε => (O (J _ ε)).debt) (hm _),
        integral_mem M (fun ε => (O (J _ ε)).debt) (hm _), hl]
      exact H.zero_profit k
    · push Not at hj
      have : ∀ x, {ε | i ≤ E.debt (O (J x ε)).debt - E.resid} = ∅ := fun x =>
        Set.eq_empty_of_forall_notMem fun ε h => absurd h (not_le.2 (hj _))
      simp [this]
  · have h0 : 0 < i := (Book.above_nonneg _).trans_lt hc.1
    by_cases hj : ∃ j, i ≤ E.resid - E.debt j
    · obtain ⟨k, hk, h1, h2⟩ := unit_in_buyback E h0 _ hj.choose_spec
      have hev : ∀ x, {ε | i ≤ E.resid - E.debt (O (J x ε)).debt}
          = {ε | (O (J x ε)).debt ∈ E.accept k} := fun x =>
        Set.ext fun ε => event_buyback E hk h1 h2 _
      rw [neg_inj.1 (hc.unique ((hquoted k i h1 h2).2 hk))]
      simp only [hev, real_mem M (fun ε => (O (J _ ε)).debt) (hm _),
        integral_mem M (fun ε => (O (J _ ε)).debt) (hm _), hl]
      exact H.zero_profit k
    · push Not at hj
      have : ∀ x, {ε | i ≤ E.resid - E.debt (O (J x ε)).debt} = ∅ := fun x =>
        Set.eq_empty_of_forall_notMem fun ε h => absurd h (not_le.2 (hj _))
      simp [this]

/-- Summing the marginal zero-profit identities yields the expected revenue identity. -/
lemma sum_revenue {E : Economy ι Unit S} {p w : ι → ℝ}
    (hl : E.lam = 1) (hμ : E.μ () = 1)
    (h : IsEquilibrium E (fun _ => w) id p (fun _ => w)) :
    ∑ j, w j * E.revenue p j = ∑ j, w j * (E.δ * E.EQ j * E.debt j) := by
  have h0 : ∀ k, p k * ∑ j ∈ E.accept k, w j = E.δ * ∑ j ∈ E.accept k, w j * E.EQ j := by
    intro k
    simpa only [univ_unique, sum_singleton, show (default : Unit) = () from rfl, hμ, one_mul]
      using h.zero_profit k
  have hr : ∀ j, w j * E.revenue p j =
      ∑ k, if j ∈ E.accept k then w j * (p k * E.inc k) else 0 := by
    intro j
    simp only [Economy.revenue, mul_sum, sum_filter, mul_ite, mul_zero]
  have hd : ∀ j, w j * (E.δ * E.EQ j * E.debt j) =
      ∑ k, if j ∈ E.accept k then w j * (E.δ * E.EQ j * E.inc k) else 0 := by
    intro j
    rw [← one_sum hl j]
    simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  simp only [hr, hd]
  rw [sum_comm, sum_comm (f := fun j k => if j ∈ E.accept k then w j * (E.δ * E.EQ j * E.inc k) else 0)]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, ← sum_filter]
  have e : univ.filter (fun j => j ∈ E.accept k) = E.accept k := by ext j; simp
  rw [e, ← sum_mul, mul_comm, mul_right_comm, h0, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- More borrowing weakly raises auction proceeds when all prices are nonnegative. -/
lemma monotone_revenue {E : Economy ι Unit S} {p : ι → ℝ}
    (hl : E.lam = 1) (hd : ∀ j, 0 ≤ E.debt j) (hp : ∀ j, 0 ≤ p j) :
    Monotone (E.revenue p) := by
  intro i j hij
  unfold Economy.revenue
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have ha : E.accept k = univ.filter (k ≤ ·) := accept_issue E (by
      rw [one_resid hl]
      exact hd k)
    simp only [mem_filter, ha, mem_univ, true_and] at hk ⊢
    exact hk.trans hij
  · exact fun k _ _ => mul_nonneg (hp k) (one_inc hl hd k)

end
end
end OR03.Full
