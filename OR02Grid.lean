import OR02GridTools

/-!
# O-R02, the infinite-horizon model on an arbitrary finite grid

For every finite set of debt levels that starts at zero and logit shocks of any scale there is an
infinite-horizon economy with two Markov equilibria for all small risk aversion. They differ in the
default decision at the largest debt level only.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

/-- Debt levels `B`, two public states drawn independently with probabilities `1 - p` and `p`. -/
noncomputable def grid {n : ℕ} (B : Fin (n + 2) → ℝ) (hB : StrictMono B) (β δ y p : ℝ) (hδ : 0 < δ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Repeated (Fin (n + 2)) Unit (Fin 2) where
  debt := B
  debt_mono := hB
  lam := 1
  y := fun _ => y
  g := fun _ _ => 0
  μ := fun _ _ => 1
  μ_pos := fun _ _ => one_pos
  μ_sum := by simp
  β := β
  δ := δ
  δ_pos := hδ
  pr := fun _ => ![1 - p, p]
  pr_nonneg := fun _ s' => by fin_cases s' <;> simp <;> linarith
  pr_sum := fun _ => by simp

/-- Increments of the grid. -/
noncomputable def ginc {n : ℕ} (B : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : ℝ :=
  B k - (univ.filter (fun j => j < k)).fold max 0 B

/-- Value of a unit of one-period debt under the default rule `d`. -/
def gbond {n : ℕ} (d : Fin 2 → Fin (n + 2) → Bool) : Fin 2 → Fin (n + 2) → ℝ :=
  fun s i => if d s i then 1 else 0

section grid

variable {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) {β δ y p : ℝ} (hδ : 0 < δ) (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1) {V Q : Fin 2 → Fin (n + 2) → ℝ}

local notation "𝓖" => Repeated.stage (grid B hB β δ y p hδ hp0 hp1) V Q

lemma grid_resid (s : Fin 2) (i : Fin (n + 2)) : (𝓖 s i).resid = 0 := by
  show (1 - (1 : ℝ)) * _ = 0; ring

lemma grid_issue (hB0 : B 0 = 0) (s : Fin 2) (i j : Fin (n + 2)) : (𝓖 s i).resid ≤ (𝓖 s i).debt j := by
  rw [grid_resid]; show 0 ≤ B j; rw [← hB0]; exact hB.monotone (Fin.zero_le j)

lemma grid_inc (hB0 : B 0 = 0) (s : Fin 2) (i k : Fin (n + 2)) : (𝓖 s i).inc k = ginc B k := by
  unfold Economy.inc
  rw [ite_eq_left (grid_issue hB hδ hp0 hp1 hB0 s i k), grid_resid]; rfl

lemma grid_accept (hB0 : B 0 = 0) (s : Fin 2) (i k : Fin (n + 2)) :
    (𝓖 s i).accept k = univ.filter (k ≤ ·) :=
  accept_issue _ (grid_issue hB hδ hp0 hp1 hB0 s i k)

lemma grid_revenue (hB0 : B 0 = 0) (s : Fin 2) (i : Fin (n + 2)) (P : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    (𝓖 s i).revenue P j = ∑ k, if k ≤ j then P k * ginc B k else 0 := by
  unfold Economy.revenue
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [grid_accept hB hδ hp0 hp1 hB0, grid_inc hB hδ hp0 hp1 hB0]
  simp only [mem_filter, mem_univ, true_and]

lemma grid_EV (s : Fin 2) (i j : Fin (n + 2)) : (𝓖 s i).EV j = (1 - p) * V 0 j + p * V 1 j := by
  show ∑ s', ![1 - p, p] s' * V s' j = _
  rw [Fin.sum_univ_two]; rfl

lemma grid_EQ (s : Fin 2) (i j : Fin (n + 2)) : (𝓖 s i).EQ j = (1 - p) * Q 0 j + p * Q 1 j := by
  show ∑ s', ![1 - p, p] s' * Q s' j = _
  rw [Fin.sum_univ_two]; rfl

include hB in
lemma ginc_nonneg (hB0 : B 0 = 0) (k : Fin (n + 2)) : 0 ≤ ginc B k := by
  have h := grid_inc (V := 0) (Q := 0) (β := 0) (y := 0) hB one_pos le_rfl zero_le_one hB0 0 0 k
  rw [← h]
  exact Economy.inc_nonneg _ (grid_issue hB one_pos le_rfl zero_le_one hB0 0 0 k)

include hB in
lemma ginc_sum (hB0 : B 0 = 0) (j : Fin (n + 2)) : ∑ k, (if k ≤ j then ginc B k else 0) = B j := by
  set E := (grid B hB 0 1 0 0 one_pos le_rfl zero_le_one).stage 0 0 0 0 with hE
  have h := E.market_clears j
  unfold Economy.quantity at h
  rw [sum_filter] at h
  have h2 : E.debt j - (1 - E.lam) * E.b0 = B j := by show B j - (1 - 1) * _ = _; ring
  rw [h2] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [hE, grid_accept hB one_pos le_rfl zero_le_one hB0, grid_inc hB one_pos le_rfl zero_le_one hB0]
  simp only [mem_filter, mem_univ, true_and]

include hB in
lemma ginc_last (hB0 : B 0 = 0) :
    ginc B (Fin.last (n + 1)) = B (Fin.last (n + 1)) - B (Fin.castSucc (Fin.last n)) := by
  have h1 := ginc_sum hB hB0 (Fin.last (n + 1))
  have h2 := ginc_sum hB hB0 (Fin.castSucc (Fin.last n))
  rw [Fin.sum_univ_castSucc] at h1 h2
  rw [ite_eq_left le_rfl] at h1
  rw [ite_eq_right (not_le.2 (Fin.castSucc_lt_last _)), add_zero] at h2
  have h3 : ∑ i : Fin (n + 1), (if Fin.castSucc i ≤ Fin.last (n + 1) then ginc B (Fin.castSucc i) else 0)
      = ∑ i : Fin (n + 1), if Fin.castSucc i ≤ Fin.castSucc (Fin.last n) then ginc B (Fin.castSucc i) else 0 :=
    sum_congr rfl fun i _ => by
      rw [ite_eq_left (Fin.le_last _), ite_eq_left (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))]
  rw [h3, h2] at h1; linarith

/-- **One auction.** Bids that solve the bid equation give a source equilibrium, and the value of the
auction is the expected maximum. -/
lemma grid_auction (hB0 : B 0 = 0) {κ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} {a : Fin 2 → ℝ}
    {d : Fin 2 → Fin (n + 2) → Bool} {r P : Fin (n + 2) → ℝ} (i : Fin (n + 2))
    (hPb : ∀ k, 0 ≤ P k ∧ P k ≤ 1)
    (hanti : Antitone fun j => (1 - p) * gbond d 0 j + p * gbond d 1 j)
    (hP : ∀ k, P k = avg (univ.filter (k ≤ ·)) (fun j => Real.exp (κ * fv B (ginc B) β y p d u a r P i j))
      (fun j => δ * ((1 - p) * gbond d 0 j + p * gbond d 1 j))) (s : Fin 2) :
    ∃ (q : Quotes (Fin (n + 2))) (o : Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
      SourceEquilibrium ((grid B hB β δ y p hδ hp0 hp1).stage (Repeated.cont (fun _ => r) a d) (gbond d) s i)
        (Measure.pi fun _ => gumbel κ) u q o ∧
      Quoted ((grid B hB β δ y p hδ hp0 hp1).stage (Repeated.cont (fun _ => r) a d) (gbond d) s i) q P ∧
      ∑ x, (1 : ℝ) * ∫ ε, payoff ((grid B hB β δ y p hδ hp0 hp1).stage (Repeated.cont (fun _ => r) a d)
        (gbond d) s i) u q x ε (o x ε) ∂(Measure.pi fun _ : Fin (n + 2) => gumbel κ)
        = emaxN (Measure.pi fun _ => gumbel κ) (fv B (ginc B) β y p d u a r P i) := by
  set E := (grid B hB β δ y p hδ hp0 hp1).stage (Repeated.cont (fun _ => r) a d) (gbond d) s i with hE
  have hval : ∀ x j, E.val u P x j = fv B (ginc B) β y p d u a r P i j := fun x j => by
    unfold Economy.val fv
    have h1 : E.cons P x j = y - B i + rv (ginc B) P j := by
      have h2 : E.cons P x j = y - 0 - B i + E.revenue P j := rfl
      rw [h2, hE, grid_revenue hB hδ hp0 hp1 hB0, sub_zero]
      unfold rv
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [min_eq_right (hPb k).2, max_eq_right (hPb k).1]
    rw [h1, hE, grid_EV]; rfl
  have hacc : ∀ k, E.accept k = univ.filter (k ≤ ·) := grid_accept hB hδ hp0 hp1 hB0 s i
  have hEQ : ∀ j, E.EQ j = (1 - p) * gbond d 0 j + p * gbond d 1 j := grid_EQ hB hδ hp0 hp1 s i
  have hfix : P = E.bidMap (logit κ) u P := by
    funext k
    rw [bidMap_known (fun _ _ => rfl) κ u P () k, hacc, hP k]
    simp only [hval, hEQ]; rfl
  have H : IsEquilibrium E (choiceLaw (Measure.pi fun _ => gumbel κ)) u P
      fun x j => logit κ (E.val u P x) j := by
    rw [choiceLaw_gumbel hκ (n + 1)]
    exact (E.isEquilibrium_iff (logit_pos κ) u _ _).2 ⟨hfix, rfl⟩
  have hord : PriceOrder E P := price_order_of_antitone H (fun x j => logit_pos κ _ j) fun i j hij => by
    rw [hEQ, hEQ]; exact hanti hij
  obtain ⟨q, o, h2, h3, -⟩ := grid_to_source (gumbel_noTies hκ) H hord
  refine ⟨q, o, h2, h3, ?_⟩
  simp only [univ_unique, sum_singleton, one_mul]
  unfold emaxN
  refine integral_congr_ae (Eventually.of_forall fun ε => ?_)
  have hpay : ∀ o', Feasible E q o' → payoff E u q default ε o' = fv B (ginc B) β y p d u a r P i o'.debt
      + ε o'.debt := fun o' ho' => by
    unfold payoff
    rw [cash_eq_revenue h3 ho', ← hval default]
    rfl
  have hopt := fun o' ho' => h2.optimal default ε o' ho'
  rw [hpay _ (h2.clears _ _)] at hopt
  simp only
  rw [hpay _ (h2.clears _ _)]
  refine le_antisymm (best_ge _ ε _) (sup'_le _ _ fun j _ => ?_)
  obtain ⟨o', ho', rfl⟩ := exists_feasible h2.covers_bid h2.covers_ask j
  have := hopt o' ho'
  rwa [hpay _ ho'] at this

/-- Values and bids that solve the joint equations and support the default rule give a Markov
equilibrium. -/
lemma grid_markov (hB0 : B 0 = 0) {κ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} {a h : Fin 2 → ℝ}
    {d : Fin 2 → Fin (n + 2) → Bool} {r : Fin (n + 2) → ℝ} {P : Fin (n + 2) → Fin (n + 2) → ℝ}
    (hPb : ∀ i k, 0 ≤ P i k ∧ P i k ≤ 1)
    (hanti : Antitone fun j => (1 - p) * gbond d 0 j + p * gbond d 1 j)
    (hr : ∀ i, r i = emaxN (Measure.pi fun _ => gumbel κ) (fv B (ginc B) β y p d u a r (P i) i))
    (hP : ∀ i k, P i k = avg (univ.filter (k ≤ ·))
      (fun j => Real.exp (κ * fv B (ginc B) β y p d u a r (P i) i j))
      (fun j => δ * ((1 - p) * gbond d 0 j + p * gbond d 1 j)))
    (ha : ∀ s, a s = u y - h s + β * ((1 - p) * a 0 + p * a 1))
    (hd : ∀ s i, (d s i = true → a s ≤ r i) ∧ (d s i = false → r i ≤ a s)) :
    ∃ (q : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
      (o : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
      (grid B hB β δ y p hδ hp0 hp1).Markov h (Measure.pi fun _ => gumbel κ) u (fun _ => r) a d (gbond d) q o ∧
      ∀ s i k t c, B k - ginc B k < t → t ≤ B k → (q s i).bid.IsPriceAt t c → c = P i k := by
  have H := fun s i => grid_auction hB hδ hp0 hp1 hB0 hκ i (hPb i) hanti (hP i) s
  choose q o h1 h2 h3 using H
  refine ⟨q, o, ⟨h1, fun s i => ?_, fun s => ?_, hd, fun s i => ?_⟩, fun s i k t c ht1 ht2 hc => ?_⟩
  · rw [hr i]; exact (h3 s i).symm
  · rw [ha s]
    show _ = ∑ _x : Unit, (1 : ℝ) * u (y - 0) - h s + β * ∑ s', ![1 - p, p] s' * a s'
    rw [Fin.sum_univ_two, univ_unique, sum_singleton, one_mul, sub_zero]; rfl
  · show gbond d s i = if d s i then 1 + (1 - (1 : ℝ)) * _ else 0
    unfold gbond
    split_ifs
    · rw [sub_self, zero_mul, add_zero]
    · rfl
  · set E := (grid B hB β δ y p hδ hp0 hp1).stage (Repeated.cont (fun _ => r) a d) (gbond d) s i with hE
    have hiss : E.resid ≤ E.debt k := grid_issue hB hδ hp0 hp1 hB0 s i k
    have hu : units E k = B k := by
      rw [units_issue E hiss, hE, grid_resid]; show B k - 0 = _; ring
    have hin : E.inc k = ginc B k := grid_inc hB hδ hp0 hp1 hB0 s i k
    have := (h2 s i k t (by rw [hu, hin, abs_of_nonneg (ginc_nonneg hB hB0 k)]; exact ht1)
      (by rw [hu]; exact ht2)).1 hiss
    exact hc.unique this

end grid

end OR02
