import OR02TwoPeriod
import OR01Arum

/-!
# O-R02, three equilibria with endogenous default

For exchangeable shocks that are not logit there is a two-period economy with one-period debt,
positive consumption and a strictly optimal default rule that has three equilibria of the paper's
auction for every CRRA and CARA coefficient in `[0, ε)`. The primitives, including the law of
second-period income and of consumption after default, are the same for all these coefficients.
-/

open Finset MeasureTheory

namespace OR02

open OR01

/-- Repayment limits are `τ1`, `n1 + τ2`, `n1 + n2 + 1` with probabilities `1 - k1`, `k1 - k2`,
`k2`. -/
noncomputable def cand (β δ k1 k2 n1 n2 τ1 τ2 : ℝ) (hδ : 0 < δ) (h1 : 0 < n1) (h2 : 0 < n2)
    (h3 : 0 ≤ k2) (h4 : k2 ≤ k1) (h5 : k1 ≤ 1) : TwoPeriod (Fin 3) Unit (Fin 3) where
  debt := ![0, n1, n1 + n2]
  debt_mono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [h1, h2]
  due := 0
  y1 := 1
  g := fun _ => 0
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_sum := by simp
  y2 := fun _ => n1 + n2 + 2
  out := ![n1 + n2 + 2 - τ1, n2 + 2 - τ2, 1]
  pr := ![1 - k1, k1 - k2, k2]
  pr_nonneg := by intro s; fin_cases s <;> simp <;> linarith
  pr_sum := by rw [Fin.sum_univ_three]; simp
  β := β
  δ := δ
  δ_pos := hδ

/-- Three equilibria of the two-period economy in which the first `b_2` units are sold at different
prices, every debt level is chosen with positive probability, consumption is positive at every
decision the government could take, and later units are cheaper than earlier ones. -/
def ThreeAuctionEquilibria (T : TwoPeriod (Fin 3) Unit (Fin 3)) (M : Measure (Fin 3 → ℝ))
    (u : ℝ → ℝ) (d : Fin 3 → Fin 3 → Bool) : Prop :=
  ∃ (q : Fin 3 → Quotes (Fin 3)) (o : Fin 3 → Unit → (Fin 3 → ℝ) → Outcome (Fin 3) (Fin 3)),
    (∀ i, T.Equilibrium M u d (q i) (o i)) ∧
    (∀ i j, 0 < law M (o i) () j) ∧
    (∀ i o', Feasible (T.auction u d) (q i) o' → 0 < T.y1 - T.g () - T.due + cash (q i) o') ∧
    (∀ i i', i ≠ i' → ∀ t, 0 < t → t ≤ T.debt 1 → ∀ c c', (q i).bid.IsPriceAt t c →
      (q i').bid.IsPriceAt t c' → c ≠ c') ∧
    ∀ i t t', 0 < t → t ≤ T.debt 1 → T.debt 1 < t' → t' ≤ T.debt 2 → ∀ c c',
      (q i).bid.IsPriceAt t c → (q i).bid.IsPriceAt t' c' → c' < c

section

variable {β δ k1 k2 n1 n2 τ1 τ2 : ℝ} (hδ : 0 < δ) (h1 : 0 < n1) (h2 : 0 < n2) (h3 : 0 < k2)
  (h4 : k2 < k1) (h5 : k1 < 1) (hβ : 0 < β) (t1 : 0 < τ1) (t1' : τ1 < n1) (t2 : 0 < τ2)
  (t2' : τ2 < n2)

local notation "𝒯" => cand β δ k1 k2 n1 n2 τ1 τ2 hδ h1 h2 h3.le h4.le h5.le

/-- The one-shot auction with the continuation values of the two-period economy. -/
noncomputable def shot (u : ℝ → ℝ) : Three where
  n1 := n1
  n2 := n2
  hn1 := h1
  hn2 := h2
  y := 1
  w := fun j => β * (TwoPeriod.auction 𝒯 u (TwoPeriod.rule 𝒯)).EV j
  q := fun j => δ * (TwoPeriod.auction 𝒯 u (TwoPeriod.rule 𝒯)).EQ j
  β := β
  hβ := hβ
  δ := δ
  hδ := hδ

include t1 t1' t2 t2'

lemma cand_no_tie (s j : Fin 3) : (𝒯).debt j ≠ (𝒯).y2 s - (𝒯).out s := by
  fin_cases s <;> fin_cases j <;> simp [cand] <;> intro h <;> linarith

lemma cand_rule : (𝒯).rule = fun s j => decide (j ≤ s) := by
  funext s j
  unfold TwoPeriod.rule
  congr 1
  fin_cases s <;> fin_cases j <;> simp [cand] <;> linarith

lemma cand_EQ (u : ℝ → ℝ) : (fun j => ((𝒯).auction u (𝒯).rule).EQ j) = ![1, k1, k2] := by
  funext j
  rw [TwoPeriod.EQ_eq, cand_rule hδ h1 h2 h3 h4 h5 t1 t1' t2 t2', sum_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [cand]

lemma cand_EV (u : ℝ → ℝ) : (fun j => ((𝒯).auction u (𝒯).rule).EV j) =
    ![(1 - k1) * u (n1 + n2 + 2) + (k1 - k2) * u (n1 + n2 + 2) + k2 * u (n1 + n2 + 2),
      (1 - k1) * u (n1 + n2 + 2 - τ1) + (k1 - k2) * u (n2 + 2) + k2 * u (n2 + 2),
      (1 - k1) * u (n1 + n2 + 2 - τ1) + (k1 - k2) * u (n2 + 2 - τ2) + k2 * u 2] := by
  funext j
  unfold Economy.EV
  show ∑ s, (𝒯).pr s * u ((𝒯).cons2 (𝒯).rule s j) = _
  rw [cand_rule hδ h1 h2 h3 h4 h5 t1 t1' t2 t2', Fin.sum_univ_three]
  have e1 : n1 + n2 + 2 - n1 = n2 + 2 := by ring
  have e2 : n1 + n2 + 2 - (n1 + n2) = 2 := by ring
  fin_cases j <;> simp [cand, TwoPeriod.cons2, e1, e2]

end

lemma mix_close {β e k a1 a2 a3 : ℝ} (hβ : 0 ≤ β) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hs : a1 + a2 + a3 = 1) {u : ℝ → ℝ} {c x1 x2 x3 : ℝ} (hc : |u c - c - k| ≤ e)
    (hx1 : |u x1 - x1 - k| ≤ e) (hx2 : |u x2 - x2 - k| ≤ e) (hx3 : |u x3 - x3 - k| ≤ e) :
    |u c + β * (a1 * u x1 + a2 * u x2 + a3 * u x3) - (1 + β) * k
      - (c + β * (a1 * x1 + a2 * x2 + a3 * x3))| ≤ (1 + β) * e := by
  rw [abs_le] at *
  have e1 : u c + β * (a1 * u x1 + a2 * u x2 + a3 * u x3) - (1 + β) * k
      - (c + β * (a1 * x1 + a2 * x2 + a3 * x3)) = (u c - c - k)
        + β * (a1 * (u x1 - x1 - k) + a2 * (u x2 - x2 - k) + a3 * (u x3 - x3 - k)) := by
    linear_combination β * k * hs
  rw [e1]
  have l1 : -e ≤ a1 * (u x1 - x1 - k) + a2 * (u x2 - x2 - k) + a3 * (u x3 - x3 - k) := by
    have := mul_le_mul_of_nonneg_left hx1.1 h1
    have := mul_le_mul_of_nonneg_left hx2.1 h2
    have := mul_le_mul_of_nonneg_left hx3.1 h3
    have : -e = a1 * -e + a2 * -e + a3 * -e := by linear_combination e * hs
    linarith
  have l2 : a1 * (u x1 - x1 - k) + a2 * (u x2 - x2 - k) + a3 * (u x3 - x3 - k) ≤ e := by
    have := mul_le_mul_of_nonneg_left hx1.2 h1
    have := mul_le_mul_of_nonneg_left hx2.2 h2
    have := mul_le_mul_of_nonneg_left hx3.2 h3
    have : e = a1 * e + a2 * e + a3 * e := by linear_combination -e * hs
    linarith
  have m1 := mul_le_mul_of_nonneg_left l1 hβ
  have m2 := mul_le_mul_of_nonneg_left l2 hβ
  constructor <;> linarith [hc.1, hc.2]

section

variable {β δ k1 k2 n1 n2 τ1 τ2 : ℝ} (hδ : 0 < δ) (h1 : 0 < n1) (h2 : 0 < n2) (h3 : 0 < k2)
  (h4 : k2 < k1) (h5 : k1 < 1) (hβ : 0 < β) (t1 : 0 < τ1) (t1' : τ1 < n1) (t2 : 0 < τ2)
  (t2' : τ2 < n2)

local notation "𝒯" => cand β δ k1 k2 n1 n2 τ1 τ2 hδ h1 h2 h3.le h4.le h5.le

local notation "𝒮" => shot hδ h1 h2 h3 h4 h5 hβ (τ1 := τ1) (τ2 := τ2)

include t1 t1' t2 t2'

/-- The first increment trades at `δ (k2 + (k1 - k2) ρ)`. -/
lemma shot_values (u : ℝ → ℝ) (ρ : ℝ) : (𝒮 u).values u ρ =
    ![u 1 + β * ((1 - k1) * u (n1 + n2 + 2) + (k1 - k2) * u (n1 + n2 + 2) + k2 * u (n1 + n2 + 2)),
      u (1 + δ * (k2 + (k1 - k2) * ρ) * n1)
        + β * ((1 - k1) * u (n1 + n2 + 2 - τ1) + (k1 - k2) * u (n2 + 2) + k2 * u (n2 + 2)),
      u (1 + (δ * (k2 + (k1 - k2) * ρ) * n1 + δ * k2 * n2))
        + β * ((1 - k1) * u (n1 + n2 + 2 - τ1) + (k1 - k2) * u (n2 + 2 - τ2) + k2 * u 2)] := by
  have hQ := cand_EQ hδ h1 h2 h3 h4 h5 t1 t1' t2 t2' (β := β) u
  have hV := cand_EV hδ h1 h2 h3 h4 h5 t1 t1' t2 t2' (β := β) u
  have q1 := congrFun hQ 1; have q2 := congrFun hQ 2
  have v0 := congrFun hV 0; have v1 := congrFun hV 1; have v2 := congrFun hV 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q1 q2 v0 v1 v2
  have hp : δ * k2 + (δ * k1 - δ * k2) * ρ = δ * (k2 + (k1 - k2) * ρ) := by ring
  unfold Three.values shot
  simp only [q1, q2, v0, v1, v2, hp]

/-- Values under a utility function that is close to `c + k` are close to the linear ones. -/
lemma near_values {u : ℝ → ℝ} {k e : ℝ}
    (hu : ∀ c, 1 ≤ c → c ≤ 1 + (δ + 1) * (n1 + n2) + 2 → |u c - c - k| ≤ e) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    |(𝒮 u).values u ρ i - (1 + β) * k - (𝒮 fun c => c).values (fun c => c) ρ i| ≤ (1 + β) * e := by
  have hδn1 := mul_pos hδ h1
  have hδn2 := mul_pos hδ h2
  have hk : 0 ≤ k2 + (k1 - k2) * ρ := by
    have := mul_nonneg (sub_nonneg.2 h4.le) hρ.1; linarith
  have hk' : k2 + (k1 - k2) * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hρ.2 (sub_nonneg.2 h4.le); linarith
  have r1 : 0 ≤ δ * (k2 + (k1 - k2) * ρ) * n1 := by positivity
  have r2 : δ * (k2 + (k1 - k2) * ρ) * n1 ≤ δ * n1 := by nlinarith
  have r3 : 0 ≤ δ * k2 * n2 := by positivity
  have r4 : δ * k2 * n2 ≤ δ * n2 := by nlinarith
  have hs : (1 - k1) + (k1 - k2) + k2 = 1 := by ring
  rw [shot_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2',
    shot_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2']
  fin_cases i
  · exact mix_close hβ.le (by linarith) (by linarith) h3.le hs (hu _ (by linarith) (by nlinarith))
      (hu _ (by linarith) (by nlinarith)) (hu _ (by linarith) (by nlinarith))
      (hu _ (by linarith) (by nlinarith))
  · exact mix_close hβ.le (by linarith) (by linarith) h3.le hs (hu _ (by linarith) (by nlinarith))
      (hu _ (by linarith) (by nlinarith)) (hu _ (by linarith) (by nlinarith))
      (hu _ (by linarith) (by nlinarith))
  · exact mix_close hβ.le (by linarith) (by linarith) h3.le hs (hu _ (by linarith) (by nlinarith))
      (hu _ (by linarith) (by nlinarith)) (hu _ (by linarith) (by nlinarith))
      (hu _ (by linarith) (by nlinarith))

/-- Under risk neutrality the values are a translate of `(0, s, s + D)`. -/
lemma linear_values {t D : ℝ} {ρ : ℝ}
    (e1 : δ * (k2 + (k1 - k2) * ρ) * n1 - β * (k1 * n1 + (1 - k1) * τ1) = t)
    (e2 : δ * k2 * n2 - β * (k2 * n2 + (k1 - k2) * τ2) = D) :
    (𝒮 fun c => c).values (fun c => c) ρ
      = fun i => ![0, t, t + D] i + (1 + β * (n1 + n2 + 2)) := by
  rw [shot_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2']
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← e1]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [← e1, ← e2]; ring

/-- Grid equilibria of the auction with endogenous default are equilibria of the paper's auction
with all the properties listed in `ThreeAuctionEquilibria`. -/
lemma lift {M : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < arum M v j) {u : ℝ → ℝ} (hd : (𝒯).Optimal u (𝒯).rule)
    {p : Fin 3 → Fin 3 → ℝ} {π : Fin 3 → Unit → Fin 3 → ℝ}
    (H : ∀ i, IsEquilibrium (𝒮 u).eco (arum M) u (p i) (π i)) (hne : ∀ i i', i ≠ i' → p i 1 ≠ p i' 1) :
    ThreeAuctionEquilibria 𝒯 M u (𝒯).rule := by
  set E := (𝒯).auction u (𝒯).rule with hE
  have hEQ : E.EQ = ![1, k1, k2] := cand_EQ hδ h1 h2 h3 h4 h5 t1 t1' t2 t2' (β := β) u
  have hanti : StrictAnti E.EQ := by
    rw [hEQ]
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    · simpa using h5
    · simpa using h4
  have H' : ∀ i, IsEquilibrium E (choiceLaw M) u (p i) (π i) := fun i =>
    IsEquilibrium.transfer (E := (𝒮 u).eco) (E' := E) rfl rfl rfl rfl rfl rfl
      (fun j => (𝒮 u).βEV j) (fun j => (𝒮 u).δEQ j) (H i)
  have hπ : ∀ i x j, 0 < π i x j := fun i x j => by rw [(H i).policy]; exact hpos _ _
  have hres : E.resid = 0 := (𝒮 u).resid
  have hiss : ∀ j, E.resid ≤ E.debt j := (𝒮 u).issue
  have hi1 : E.inc 1 = n1 := (𝒮 u).inc1
  have hi2 : E.inc 2 = n2 := (𝒮 u).inc2
  have hd1 : E.debt 1 = n1 := rfl
  have hd2 : E.debt 2 = n1 + n2 := rfl
  have hu1 : units E 1 = n1 := by rw [units_issue E (hiss 1), hd1, hres, sub_zero]
  have hu2 : units E 2 = n1 + n2 := by rw [units_issue E (hiss 2), hd2, hres, sub_zero]
  choose q o h6 h7 h8 using fun i => grid_to_source hties (H' i)
    (price_order_of_antitone (H' i) (hπ i) hanti.antitone)
  have hq1 : ∀ i t, 0 < t → t ≤ n1 → (q i).bid.IsPriceAt t (p i 1) := fun i t h0 h' =>
    (h7 i 1 t (by rw [hu1, hi1, abs_of_pos h1]; linarith) (by rw [hu1]; exact h')).1 (hiss 1)
  have hq2 : ∀ i t, n1 < t → t ≤ n1 + n2 → (q i).bid.IsPriceAt t (p i 2) := fun i t h0 h' =>
    (h7 i 2 t (by rw [hu2, hi2, abs_of_pos h2]; linarith) (by rw [hu2]; exact h')).1 (hiss 2)
  refine ⟨q, o, fun i => ⟨hd, h6 i⟩, fun i j => ?_, fun i o' ho' => ?_, fun i i' hii t h0 h' c c' hc
    hc' => ?_, fun i t t' h0 h' h0' h'' c c' hc hc' => ?_⟩
  · rw [h8 i]; exact hπ i () j
  · rw [cash_eq_revenue (h7 i) ho']
    have : 0 ≤ E.revenue (p i) o'.debt := sum_nonneg fun k _ => mul_nonneg
      (price_nonneg (H' i) (hπ i) (fun j => ((𝒯).EQ_mem u _ j).1) k) (E.inc_nonneg (hiss k))
    show 0 < (1 : ℝ) - 0 - 0 + _
    linarith
  · rw [hc.unique (hq1 i t h0 h'), hc'.unique (hq1 i' t h0 h')]; exact hne i i' hii
  · rw [hc.unique (hq1 i t h0 h'), hc'.unique (hq2 i t' h0' h'')]
    exact price_lt_of_strictAnti (H' i) (hπ i) hanti (by simp [hiss]) (by decide)

include hβ in
/-- Two points of the choice problem at which the share of the medium debt level rises give three
equilibria for all small risk aversion. -/
theorem three_of_crossing {M : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hP : ExchangeableNoise (arum M)) {a b s1 s2 D : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (e1 : δ * (k2 + (k1 - k2) * a) * n1 - β * (k1 * n1 + (1 - k1) * τ1) = s1)
    (e2 : δ * (k2 + (k1 - k2) * b) * n1 - β * (k1 * n1 + (1 - k1) * τ1) = s2)
    (e3 : δ * k2 * n2 - β * (k2 * n2 + (k1 - k2) * τ2) = D)
    (r1 : Three.share (arum M) ![0, s1, s1 + D] < a)
    (r2 : b < Three.share (arum M) ![0, s2, s2 + D]) {U : ℝ → ℝ → ℝ}
    (hU : LinearLimit U 1 (Set.Icc 1 (1 + (δ + 1) * (n1 + n2) + 2))) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ThreeAuctionEquilibria 𝒯 M (U γ) (𝒯).rule := by
  set L := (δ + 1) * (n1 + n2) + 2 with hL
  have hδn1 := mul_pos hδ h1
  have hδn2 := mul_pos hδ h2
  have hLp : 0 < L := by rw [hL]; positivity
  have hsc := Three.continuous_share hP.pos hP.cont
  set va := (𝒮 fun c => c).values (fun c => c) a with hva
  set vb := (𝒮 fun c => c).values (fun c => c) b with hvb
  have r1' : Three.share (arum M) va < a := by
    rw [hva, linear_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2' e1 e3, hP.share_shift]; exact r1
  have r2' : b < Three.share (arum M) vb := by
    rw [hvb, linear_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2' e2 e3, hP.share_shift]; exact r2
  obtain ⟨ta, hta, ka⟩ := Metric.eventually_nhds_iff.1
    (hsc.continuousAt.eventually_lt continuousAt_const r1')
  obtain ⟨tb, htb, kb⟩ := Metric.eventually_nhds_iff.1
    (continuousAt_const.eventually_lt hsc.continuousAt r2')
  set τ := min ta tb with hτ
  have hτp : 0 < τ := lt_min hta htb
  set η := min (1 / 2) (τ / (2 * (1 + β) * L)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : (1 + β) * (η * L) < τ := by
    have : η * (2 * (1 + β) * L) ≤ τ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  obtain ⟨ε, hε, h⟩ := hU η hη0
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hN := h γ g0 g1
  have hC1 : (1 : ℝ) ∈ Set.Icc 1 (1 + (δ + 1) * (n1 + n2) + 2) := ⟨le_rfl, by linarith⟩
  -- monotonicity on the relevant range
  have hmono : MonotoneOn (U γ) (Set.Icc 1 (1 + (δ + 1) * (n1 + n2) + 2)) := by
    intro c hc c' hc' hcc
    have := (abs_le.1 (hN c' hc' c hc)).1
    rw [abs_of_nonneg (sub_nonneg.2 hcc)] at this
    unfold Economy.bend at this
    nlinarith
  have hcl : ∀ c, 1 ≤ c → c ≤ 1 + (δ + 1) * (n1 + n2) + 2 →
      |U γ c - c - (U γ 1 - 1)| ≤ η * L := by
    intro c hc1 hc2
    have := hN c ⟨hc1, hc2⟩ 1 hC1
    unfold Economy.bend at this
    rw [show U γ c - c - (U γ 1 - 1) = U γ c - 1 * c - (U γ 1 - 1 * 1) by ring]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hopt : (𝒯).Optimal (U γ) (𝒯).rule := by
    refine TwoPeriod.rule_optimal _ hmono (fun s => ?_) fun s j => ?_
    · fin_cases s <;> simp [cand] <;> constructor! <;> nlinarith
    · fin_cases j <;> simp [cand] <;> constructor! <;> nlinarith
  have hclose : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, dist (fun i => (𝒮 (U γ)).values (U γ) ρ i
      + -((1 + β) * (U γ 1 - 1))) ((𝒮 fun c => c).values (fun c => c) ρ) < τ := by
    intro ρ hρ
    rw [dist_pi_lt_iff hτp]
    intro i
    rw [Real.dist_eq, ← sub_eq_add_neg]
    exact (near_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2' hcl hρ i).trans_lt hη2
  have c1 : Three.share (arum M) ((𝒮 (U γ)).values (U γ) a) < a := by
    rw [← hP.share_shift _ (-((1 + β) * (U γ 1 - 1)))]
    exact ka ((hclose a ⟨ha.le, by linarith⟩).trans_le (min_le_left _ _))
  have c2 : b < Three.share (arum M) ((𝒮 (U γ)).values (U γ) b) := by
    rw [← hP.share_shift _ (-((1 + β) * (U γ 1 - 1)))]
    exact kb ((hclose b ⟨by linarith, hb.le⟩).trans_le (min_le_right _ _))
  have hUc : ContinuousOn (U γ) (Set.Icc 1 (1 + (δ + 1) * (n1 + n2) + 2)) :=
    hN.continuousOn hη0.le
  have hcont : ContinuousOn (fun ρ => Three.share (arum M) ((𝒮 (U γ)).values (U γ) ρ))
      (Set.Icc 0 1) := by
    refine hsc.comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => ?_
    simp only [shot_values hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2']
    have hrange : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ δ * (k2 + (k1 - k2) * ρ) * n1 ∧
        δ * (k2 + (k1 - k2) * ρ) * n1 ≤ δ * n1 := by
      intro ρ hρ
      have hk : 0 ≤ k2 + (k1 - k2) * ρ := by
        have := mul_nonneg (sub_nonneg.2 h4.le) hρ.1; linarith
      have hk' : k2 + (k1 - k2) * ρ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hρ.2 (sub_nonneg.2 h4.le); linarith
      exact ⟨by positivity, by nlinarith⟩
    have r3 : 0 ≤ δ * k2 * n2 := by positivity
    have r4 : δ * k2 * n2 ≤ δ * n2 := by nlinarith
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact continuousOn_const
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ContinuousOn.add (hUc.comp (by fun_prop) fun ρ hρ => ?_) continuousOn_const
      have := hrange ρ hρ
      exact ⟨by linarith, by nlinarith⟩
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      refine ContinuousOn.add (hUc.comp (by fun_prop) fun ρ hρ => ?_) continuousOn_const
      have := hrange ρ hρ
      exact ⟨by linarith, by nlinarith⟩
  have hQ := cand_EQ hδ h1 h2 h3 h4 h5 t1 t1' t2 t2' (β := β) (U γ)
  have hq : (𝒮 (U γ)).q 1 ≠ (𝒮 (U γ)).q 2 := by
    have q1 := congrFun hQ 1; have q2 := congrFun hQ 2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at q1 q2
    show δ * _ ≠ δ * _
    rw [q1, q2]
    exact fun h => h4.ne' (mul_left_cancel₀ hδ.ne' h)
  obtain ⟨x₁, x₂, x₃, he₁, he₂, he₃, d₁, d₂, d₃⟩ :=
    (𝒮 (U γ)).three_equilibria hP.pos hq hcont ha hab hb c1 c2
  refine lift hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2' hties hP.pos hopt (p := ![x₁.1, x₂.1, x₃.1])
    (π := ![x₁.2, x₂.2, x₃.2]) (fun i => ?_) fun i i' hii => ?_
  · fin_cases i
    exacts [he₁, he₂, he₃]
  · fin_cases i <;> fin_cases i' <;> simp only [ne_eq, not_true_eq_false] at hii ⊢
    · exact d₁
    · exact d₃
    · exact d₁.symm
    · exact d₂
    · exact d₃.symm
    · exact d₂.symm

end

/-- **Self-fulfilling debt prices with endogenous default.** Let the government be more impatient
than the lenders and let the preference shocks to three debt levels be exchangeable, without ties,
with full support, and not logit. There is a two-period economy in which

* period-2 income and the consumption available after default are positive and do not depend on
  risk aversion, and the default decision that maximises period-2 utility is strict everywhere;
* for every CRRA and every CARA coefficient in `[0, ε)` the auction of the paper has at least three
  equilibria, with different prices for the same units, which are traded with positive probability.
-/
theorem endogenous_multiplicity {M : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure M]
    (hties : NoTies M) (hP : ExchangeableNoise (arum M)) (hne : ¬ ∃ κ, 0 ≤ κ ∧ arum M = logit κ)
    {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ) :
    ∃ T : TwoPeriod (Fin 3) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.due = 0 ∧ T.debt 0 = 0 ∧
      0 < T.debt 1 ∧
      (∀ s, 0 < T.out s) ∧ (∀ s j, 0 < T.y2 s - T.debt j) ∧
      (∀ s j, T.debt j ≠ T.y2 s - T.out s) ∧
      (∀ p : Fin 3 → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ T.δ) → ∀ x j,
        0 < (T.auction (fun c => c) T.rule).cons p x j) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ThreeAuctionEquilibria T M (crra γ) T.rule ∧
        ThreeAuctionEquilibria T M (cara γ) T.rule := by
  have : ∃ D s1 s2 : ℝ, s1 ≤ s2 ∧
      Three.share (arum M) ![0, s1, s1 + D] < Three.share (arum M) ![0, s2, s2 + D] := by
    by_contra hcon
    push Not at hcon
    exact hne (hP.logit_of_antitone hcon)
  obtain ⟨D, s1, s2, hs, hr⟩ := this
  have hs' : s1 < s2 := lt_of_le_of_ne hs fun h => by rw [h] at hr; exact lt_irrefl _ hr
  obtain ⟨a, b, k1, k2, n1, n2, τ1, τ2, ha, hab, hb, h3, h4, h5, h1, h2, t1, t1', t2, t2', e1, e2,
    e3⟩ := exists_params (D := D) hβ hβδ hs' (Three.share_mem hP.pos _).1 hr
      (Three.share_mem hP.pos _).2
  have hδ : 0 < δ := hβ.trans hβδ
  have ha0 := (Three.share_mem hP.pos ![0, s1, s1 + D]).1.trans ha
  have hb1 := hb.trans (Three.share_mem hP.pos ![0, s2, s2 + D]).2
  obtain ⟨ε₁, hε₁, k₁⟩ := three_of_crossing hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2' hties hP ha0 hab hb1
    e1 e2 e3 ha hb (U := crra) (crra_linearLimit one_pos)
  obtain ⟨ε₂, hε₂, k₂⟩ := three_of_crossing hδ h1 h2 h3 h4 h5 hβ t1 t1' t2 t2' hties hP ha0 hab hb1
    e1 e2 e3 ha hb (U := cara) (cara_linearLimit _ _)
  refine ⟨cand β δ k1 k2 n1 n2 τ1 τ2 hδ h1 h2 h3.le h4.le h5.le, rfl, rfl, rfl, rfl, h1, fun s => ?_,
    fun s j => ?_, cand_no_tie hδ h1 h2 h3 h4 h5 t1 t1' t2 t2', fun p hp x j => ?_, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun γ g0 g1 => ⟨k₁ γ g0 (g1.trans_le (min_le_left _ _)),
      k₂ γ g0 (g1.trans_le (min_le_right _ _))⟩⟩
  · fin_cases s <;> simp [cand] <;> linarith
  · fin_cases j <;> simp [cand] <;> linarith
  · set S := shot hδ h1 h2 h3 h4 h5 hβ (τ1 := τ1) (τ2 := τ2) fun c => c
    have hrev : 0 ≤ S.eco.revenue p j := sum_nonneg fun k _ => mul_nonneg (hp k).1
      (S.eco.inc_nonneg (S.issue k))
    show 0 < (1 : ℝ) - 0 - 0 + S.eco.revenue p j
    linarith

end OR02
