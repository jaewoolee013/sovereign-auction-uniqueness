import OR02Noise
import OR02LongTools

/-!
# O-R02, the infinite-horizon model with a random cost of default, at the level of the paper's auction

`OR02Smooth` works with bids for the increments of the debt grid. Here the equilibrium is the one of
the paper: arbitrary bid books, a decision that is optimal for every realisation of the taste shocks,
price priority, and zero profit unit by unit. With one-period debt and increasing utility the two
descriptions have the same solutions, because the value of repaying falls with the debt that is due.
So the counts of equilibria in `default_noise` are counts of equilibria of the paper's model.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

section general

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

namespace Repeated

/-- Markov equilibrium with one-period debt and a random cost of default, stated with the auction of
the paper. -/
structure RandomCostSource (R : Repeated ι X S) (h : S → ℝ) (η : ℝ) (z : ι) (ζ : Measure ℝ)
    (M : Measure (ι → ℝ)) (u : ℝ → ℝ) (VR : S → ι → ℝ) (VD : S → ℝ) (q : S → ι → Quotes L)
    (o : S → ι → X → (ι → ℝ) → Outcome ι L) : Prop where
  auction : ∀ s b, SourceEquilibrium (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) M u (q s b) (o s b)
  repay : ∀ s b, VR s b = ∑ x, R.μ s x *
    ∫ ε, payoff (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) u (q s b) x ε (o s b x ε) ∂M
  exclusion : ∀ s, VD s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s
    + R.β * ∑ s', R.pr s s' * (η * wv ζ VR VD s' z + (1 - η) * VD s')

end Repeated

/-- The value of the auction is the expected maximum over the debt levels. -/
lemma source_value [Nonempty ι] {E : Economy ι X S} {M : Measure (ι → ℝ)} {u : ℝ → ℝ} {q : Quotes L}
    {o : X → (ι → ℝ) → Outcome ι L} {p : ι → ℝ} (H : SourceEquilibrium E M u q o) (hq : Quoted E q p) (x : X) :
    ∫ ε, payoff E u q x ε (o x ε) ∂M = emaxN M (E.val u p x) := by
  unfold emaxN
  refine integral_congr_ae (Eventually.of_forall fun ε => ?_)
  have hpay : ∀ o', Feasible E q o' → payoff E u q x ε o' = E.val u p x o'.debt + ε o'.debt := fun o' ho' => by
    unfold payoff
    rw [cash_eq_revenue hq ho']
    rfl
  have hopt := fun o' ho' => H.optimal x ε o' ho'
  rw [hpay _ (H.clears _ _)] at hopt
  simp only
  rw [hpay _ (H.clears _ _)]
  refine le_antisymm (best_ge _ ε _) (sup'_le _ _ fun j _ => ?_)
  obtain ⟨o', ho', rfl⟩ := exists_feasible H.covers_bid H.covers_ask j
  have := hopt o' ho'
  rwa [hpay _ ho'] at this

/-- With one-period debt every unit that can be sold belongs to one increment. -/
lemma exists_increment {E : Economy ι X S} (hl : E.lam = 1) (hd : ∀ j, 0 ≤ E.debt j) {t : ℝ} (ht : 0 < t) {j : ι}
    (hj : t ≤ E.debt j) : ∃ k, units E k - |E.inc k| < t ∧ t ≤ units E k ∧ E.resid ≤ E.debt k := by
  have hr := one_resid (E := E) hl
  obtain ⟨k, hk, hmin⟩ := exists_min_image (univ.filter fun k => t ≤ E.debt k) id ⟨j, by simpa using hj⟩
  simp only [mem_filter, mem_univ, true_and, id] at hk hmin
  have hiss : E.resid ≤ E.debt k := by rw [hr]; exact hd k
  have hu : units E k = E.debt k := by unfold units; rw [hr, sub_zero, abs_of_nonneg (hd k)]
  refine ⟨k, ?_, by rw [hu]; exact hk, hiss⟩
  rw [hu, abs_of_nonneg (E.inc_nonneg hiss)]
  unfold Economy.inc
  rw [ite_eq_left hiss, sub_sub_cancel, fold_max_lt]
  refine ⟨by rw [hr]; exact ht, fun i hi => ?_⟩
  simp only [mem_filter, mem_univ, true_and] at hi
  by_contra hc
  exact absurd (hmin i (not_lt.1 hc)) (not_le.2 hi)

/-- With one-period debt the auction does not depend on the debt that is due. -/
lemma one_accept_eq {E E' : Economy ι X S} (hl : E.lam = 1) (hl' : E'.lam = 1) (hd : E.debt = E'.debt) (k : ι) :
    E.accept k = E'.accept k := by
  unfold Economy.accept
  rw [one_resid hl, one_resid hl', hd]

lemma one_revenue_eq {E E' : Economy ι X S} (hl : E.lam = 1) (hl' : E'.lam = 1) (hd : E.debt = E'.debt)
    (p : ι → ℝ) (j : ι) : E.revenue p j = E'.revenue p j := by
  unfold Economy.revenue Economy.inc
  simp only [one_accept_eq hl hl' hd]
  rw [one_resid hl, one_resid hl', hd]

end general

section smooth

variable {n : ℕ} {X S L : Type*} [Fintype X] [Fintype S] [Fintype L] {R : Repeated (Fin (n + 1)) X S}
  {h : S → ℝ} {η : ℝ} {z : Fin (n + 1)} {ζ : Measure ℝ} {κ : ℝ} {u : ℝ → ℝ} {T m ℓ : ℝ}

/-- An equilibrium of the paper's auctions gives bids on the increments. -/
lemma randomCost_of_source (hκ : 0 < κ) {VR : S → Fin (n + 1) → ℝ} {VD : S → ℝ} {q : S → Fin (n + 1) → Quotes L}
    {o : S → Fin (n + 1) → X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) L}
    (H : R.RandomCostSource h η z ζ (Measure.pi fun _ => gumbel κ) u VR VD q o) :
    ∃ P, R.RandomCost h η z ζ κ u VR VD P (fun s b => law (Measure.pi fun _ => gumbel κ) (o s b)) ∧
      ∀ s b, Quoted (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) (q s b) (P s b) := by
  have hpos : ∀ v j, 0 < choiceLaw (Measure.pi fun _ : Fin (n + 1) => gumbel κ) v j := fun v j => by
    rw [choiceLaw_gumbel hκ n]; exact logit_pos _ _ _
  have G := fun s b => source_to_grid (gumbel_noTies hκ) hpos (H.auction s b)
  choose P h1 h2 _ using G
  refine ⟨P, ⟨fun s b => ?_, fun s b => ?_, H.exclusion⟩, h2⟩
  · have := h1 s b; rwa [choiceLaw_gumbel hκ n] at this
  · rw [H.repay s b]
    exact sum_congr rfl fun x _ => by rw [source_value (H.auction s b) (h2 s b) x]

/-- Bids on the increments give bid books and decisions if the bond value does not rise with debt. -/
lemma source_of_randomCost (hκ : 0 < κ) {VR : S → Fin (n + 1) → ℝ} {VD : S → ℝ}
    {P : S → Fin (n + 1) → Fin (n + 1) → ℝ} {π : S → Fin (n + 1) → X → Fin (n + 1) → ℝ}
    (H : R.RandomCost h η z ζ κ u VR VD P π)
    (hanti : ∀ s b, Antitone (R.stage (wv ζ VR VD) (rp ζ VR VD) s b).EQ) :
    ∃ (q : S → Fin (n + 1) → Quotes (Fin (n + 1)))
      (o : S → Fin (n + 1) → X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) (Fin (n + 1))),
      R.RandomCostSource h η z ζ (Measure.pi fun _ => gumbel κ) u VR VD q o ∧
      ∀ s b, Quoted (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) (q s b) (P s b) ∧
        law (Measure.pi fun _ => gumbel κ) (o s b) = π s b := by
  have G : ∀ s b, ∃ (q : Quotes (Fin (n + 1))) (o : X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) (Fin (n + 1))),
      SourceEquilibrium (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) (Measure.pi fun _ => gumbel κ) u q o ∧
      Quoted (R.stage (wv ζ VR VD) (rp ζ VR VD) s b) q (P s b) ∧
      law (Measure.pi fun _ => gumbel κ) o = π s b := fun s b => by
    have h1 := H.auction s b
    refine grid_to_source (gumbel_noTies hκ) (by rwa [choiceLaw_gumbel hκ n])
      (price_order_of_antitone h1 (fun x j => ?_) (hanti s b))
    rw [h1.policy]; exact logit_pos _ _ _
  choose q o g1 g2 g3 using G
  refine ⟨q, o, ⟨g1, fun s b => ?_, H.exclusion⟩, fun s b => ⟨g2 s b, g3 s b⟩⟩
  rw [H.repay s b]
  exact sum_congr rfl fun x _ => by rw [source_value (g1 s b) (g2 s b) x]

variable [IsProbabilityMeasure ζ]

/-- Bids of an equilibrium lie between zero and one. -/
lemma randomCost_bids (H : Tame R η ζ u T m ℓ) {VR : S → Fin (n + 1) → ℝ} {VD : S → ℝ}
    {P : S → Fin (n + 1) → Fin (n + 1) → ℝ} {π : S → Fin (n + 1) → X → Fin (n + 1) → ℝ}
    (hE : R.RandomCost h η z ζ κ u VR VD P π) (s : S) (b k : Fin (n + 1)) : 0 ≤ P s b k ∧ P s b k ≤ 1 := by
  have h1 := congrFun (((R.stage (wv ζ VR VD) (rp ζ VR VD) s b).isEquilibrium_iff (logit_pos κ) u _ _).1 (hE.auction s b)).1 k
  rw [h1]
  refine avg_mem ((R.stage (wv ζ VR VD) (rp ζ VR VD) s b).prod_nonempty k) _ _
    (fun w _ => (R.stage (wv ζ VR VD) (rp ζ VR VD) s b).weight_pos (logit_pos κ) u _ w) fun w _ => ?_
  have h2 := mean_mem (R.pr_nonneg s) (R.pr_sum s) fun s' => rp_mem (ζ := ζ) VR VD s' w.2
  exact ⟨mul_nonneg R.δ_pos.le h2.1, (mul_le_of_le_one_left h2.1 H.δ1).trans h2.2⟩

/-- **The value of repaying falls with the debt that is due.** -/
theorem randomCost_antitone (H : Tame R η ζ u T m ℓ) (hκ : 0 < κ)
    (hsmall : 4 * R.δ * ℓ * (m * T) * (κ * (m * T) + 2) ≤ 1 - R.β)
    (hmono : ∀ s x, MonotoneOn u (Set.Icc (R.y s - R.g s x - T) (R.y s - R.g s x + T)))
    {VR : S → Fin (n + 1) → ℝ} {VD : S → ℝ} {P : S → Fin (n + 1) → Fin (n + 1) → ℝ}
    {π : S → Fin (n + 1) → X → Fin (n + 1) → ℝ} (hE : R.RandomCost h η z ζ κ u VR VD P π) (s : S) :
    Antitone (VR s) := by
  intro b b' hbb
  have hT := H.T_pos; have hm := H.m_pos; have hδ := R.δ_pos; have hℓ := H.ℓ0; have hβ := H.β0
  have h1β : 0 < 1 - R.β := by linarith [H.β1]
  have hint : ∀ j, Integrable (fun ε : Fin (n + 1) → ℝ => ε j) (Measure.pi fun _ : Fin (n + 1) => gumbel κ) :=
    fun j => integrable_coordinate (integrable_gumbel κ) j
  have hPm := randomCost_bids H hE
  have hpol : ∀ s b, P s b = (R.stage (wv ζ VR VD) (rp ζ VR VD) s b).bidMap (logit κ) u (P s b) := fun s b =>
    (((R.stage (wv ζ VR VD) (rp ζ VR VD) s b).isEquilibrium_iff (logit_pos κ) u _ _).1 (hE.auction s b)).1
  set K : ℝ := 2 * (m * T) / (1 - R.β) with hK
  have hK0 : 0 < K := by positivity
  set e : SV (Fin (n + 1)) S := (VR, VD, fun s b k => K * P s b k) with he
  -- consumption
  have hcons : ∀ b x j, (stg R ζ e s b).cons (P s b) x j
      ∈ Set.Icc (R.y s - R.g s x - T) (R.y s - R.g s x + T) := fun b x j => stg_cons H e s b (hPm s b) x j
  have hceq : ∀ b x j, (stg R ζ e s b).cons (P s b) x j
      = R.y s - R.g s x - R.debt b + (stg R ζ e s 0).revenue (P s b) j := fun b x j => by
    rw [← one_revenue_eq (E := stg R ζ e s b) (E' := stg R ζ e s 0) H.lam H.lam rfl]; rfl
  have hveq : ∀ b x j, (stg R ζ e s b).val u (P s b) x j
      = u ((stg R ζ e s b).cons (P s b) x j) + R.β * (stg R ζ e s 0).EV j := fun _ _ _ => rfl
  -- spread of the values of repaying
  have hspread : ∀ s i j, |e.1 s i - e.1 s j| ≤ m * (2 * T) := by
    intro s i j
    have h1 : e.1 s i - e.1 s j = ∑ x, R.μ s x * (emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e s i).val u (P s i) x)
        - emaxN (Measure.pi fun _ => gumbel κ) ((stg R ζ e s j).val u (P s j) x)) := by
      show VR s i - VR s j = _
      rw [hE.repay s i, hE.repay s j, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => (mul_sub _ _ _).symm
    rw [h1]
    refine mean_abs (fun x => (R.μ_pos s x).le) (R.μ_sum s) fun x => emaxN_close hint fun k => ?_
    have c1 := stg_cons H e s i (hPm s i) x k
    have c2 := stg_cons H e s j (hPm s j) x k
    have h3 : (stg R ζ e s i).val u (P s i) x k - (stg R ζ e s j).val u (P s j) x k
        = u ((stg R ζ e s i).cons (P s i) x k) - u ((stg R ζ e s j).cons (P s j) x k) := by
      show u _ + R.β * (stg R ζ e s i).EV k - (u _ + R.β * (stg R ζ e s j).EV k) = _
      have : (stg R ζ e s i).EV k = (stg R ζ e s j).EV k := rfl
      rw [this]; ring
    rw [h3]
    refine (H.slope s x _ c1 _ c2).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  -- the bids at the two debt levels are close
  obtain ⟨k0, -, hk0⟩ := exists_max_image univ (fun k => |P s b k - P s b' k|) univ_nonempty
  set q := |P s b k0 - P s b' k0| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  have hgap : 0 ≤ R.debt b' - R.debt b := sub_nonneg.2 (R.debt_mono.monotone hbb)
  have hrev : ∀ j, |(stg R ζ e s 0).revenue (P s b) j - (stg R ζ e s 0).revenue (P s b') j| ≤ q * T := fun j =>
    (one_rev_close (E := stg R ζ e s 0) H.lam (fun j => (H.debt j).1) (fun k => hk0 k (mem_univ k)) j).trans
      (mul_le_mul_of_nonneg_left (H.debt j).2 hq0)
  have hval : ∀ x j, |(stg R ζ e s b).val u (P s b) x j - (stg R ζ e s b').val u (P s b') x j|
      ≤ m * (R.debt b' - R.debt b + q * T) := fun x j => by
    rw [hveq, hveq, add_sub_add_right_eq_sub]
    refine (H.slope s x _ (hcons b x j) _ (hcons b' x j)).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    rw [hceq, hceq]
    have := abs_le.1 (hrev j)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hclose : q ≤ R.δ * (ℓ * (m * (2 * T))) * (κ * (m * (R.debt b' - R.debt b + q * T))) + 0 := by
    have key := bidMap_close (E := stg R ζ e s b) (E' := stg R ζ e s b') (p := P s b) (p' := P s b') (k := k0)
      hκ.le rfl rfl (one_accept_eq (E := stg R ζ e s b) (E' := stg R ζ e s b') H.lam H.lam rfl k0) hval
      (EQ_spread H hspread s b) (D := 0) fun j => by
        have : (stg R ζ e s b).δ * (stg R ζ e s b).EQ j = (stg R ζ e s b').δ * (stg R ζ e s b').EQ j := rfl
        rw [this, sub_self, abs_zero]
    have e1 := congrFun (hpol s b) k0
    have e2 := congrFun (hpol s b') k0
    calc q = |(stg R ζ e s b).bidMap (logit κ) u (P s b) k0 - (stg R ζ e s b').bidMap (logit κ) u (P s b') k0| := by
          rw [hq]; exact congrArg₂ (fun x y => |x - y|) e1 e2
      _ ≤ _ := key
  -- hence revenue rises by less than the extra debt service
  set r := 2 * R.δ * ℓ * (m * T) * (κ * (m * T)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    have : 0 ≤ R.δ * ℓ * (m * T) := by positivity
    linarith
  have hqT : q * T ≤ R.debt b' - R.debt b := by
    have h1 : q * T ≤ r * (R.debt b' - R.debt b + q * T) := by
      have := mul_le_mul_of_nonneg_right hclose hT.le
      calc q * T ≤ _ := this
        _ = _ := by rw [hr]; ring
    have h2 : 0 ≤ q * T := by positivity
    nlinarith
  rw [hE.repay s b, hE.repay s b']
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (emaxN_mono hint fun j => ?_) (R.μ_pos s x).le
  show (stg R ζ e s b').val u (P s b') x j ≤ (stg R ζ e s b).val u (P s b) x j
  rw [hveq, hveq]
  refine add_le_add (hmono s x (hcons b' x j) (hcons b x j) ?_) le_rfl
  rw [hceq, hceq]
  have := abs_le.1 (hrev j)
  linarith [this.1, this.2]

/-- The probability of repayment falls with debt when the value of repaying does. -/
lemma EQ_antitone {VR : S → Fin (n + 1) → ℝ} {VD : S → ℝ} (hV : ∀ s, Antitone (VR s)) (s : S) (b : Fin (n + 1)) :
    Antitone (R.stage (wv ζ VR VD) (rp ζ VR VD) s b).EQ := by
  intro i j hij
  refine sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (R.pr_nonneg s s')
  show rp ζ VR VD s' j ≤ rp ζ VR VD s' i
  rw [rp_eq, rp_eq]
  exact measureReal_mono (Set.Iic_subset_Iic.2 (by linarith [hV s' hij]))

/-- **Exactly one Markov equilibrium of the paper's model** with one-period debt, private spending,
re-entry and a random cost of default. Under the condition of `random_cost_unique` and for utility
that does not fall with consumption, an equilibrium with bid books exists, and any two have the same
values, the same choice probabilities, and the same price for every unit that the debt grid allows
to sell. -/
theorem random_cost_source (H : Tame R η ζ u T m ℓ) (hκ : 0 < κ)
    (hsmall : 4 * R.δ * ℓ * (m * T) * (κ * (m * T) + 2) ≤ 1 - R.β)
    (hmono : ∀ s x, MonotoneOn u (Set.Icc (R.y s - R.g s x - T) (R.y s - R.g s x + T))) :
    (∃ VR VD, ∃ (q : S → Fin (n + 1) → Quotes (Fin (n + 1)))
        (o : S → Fin (n + 1) → X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) (Fin (n + 1))),
      R.RandomCostSource h η z ζ (Measure.pi fun _ => gumbel κ) u VR VD q o) ∧
    ∀ VR VR' VD VD' (q q' : S → Fin (n + 1) → Quotes L)
      (o o' : S → Fin (n + 1) → X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) L),
      R.RandomCostSource h η z ζ (Measure.pi fun _ => gumbel κ) u VR VD q o →
      R.RandomCostSource h η z ζ (Measure.pi fun _ => gumbel κ) u VR' VD' q' o' →
      VR = VR' ∧ VD = VD' ∧
      (∀ s b, law (Measure.pi fun _ => gumbel κ) (o s b) = law (Measure.pi fun _ => gumbel κ) (o' s b)) ∧
      ∀ s b j t c c', 0 < t → t ≤ R.debt j → (q s b).bid.IsPriceAt t c → (q' s b).bid.IsPriceAt t c' → c = c' := by
  obtain ⟨⟨VR, VD, P, π⟩, hE, huniq⟩ := random_cost_unique (h := h) (z := z) H hκ hsmall
  constructor
  · obtain ⟨q, o, h1, -⟩ := source_of_randomCost hκ hE
      (EQ_antitone (randomCost_antitone H hκ hsmall hmono hE))
    exact ⟨VR, VD, q, o, h1⟩
  · intro VR1 VR2 VD1 VD2 q1 q2 o1 o2 H1 H2
    obtain ⟨P1, G1, Q1⟩ := randomCost_of_source hκ H1
    obtain ⟨P2, G2, Q2⟩ := randomCost_of_source hκ H2
    have e := (huniq (VR1, VD1, P1, _) G1).trans (huniq (VR2, VD2, P2, _) G2).symm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, e4⟩ := e
    refine ⟨rfl, rfl, fun s b => congrFun (congrFun e4 s) b, fun s b j t c c' ht hj hc hc' => ?_⟩
    obtain ⟨k, k1, k2, k3⟩ := exists_increment (E := R.stage (wv ζ VR1 VD1) (rp ζ VR1 VD1) s b) H.lam
      (fun j => (H.debt j).1) ht hj
    exact (hc.unique ((Q1 s b k t k1 k2).1 k3)).trans (((Q2 s b k t k1 k2).1 k3).unique hc')

end smooth

/-- CRRA utility rises with consumption. -/
lemma crra_monotoneOn {γ a b : ℝ} (ha : 0 < a) : MonotoneOn (crra γ) (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun c hc => (hasDerivAt_crra (ha.trans_le hc.1)).continuousAt.continuousWithinAt)
    (fun c hc => (hasDerivAt_crra (ha.trans_le (interior_subset hc).1)).differentiableAt.differentiableWithinAt)
    fun c hc => by
      have h0 : 0 < c := ha.trans_le (interior_subset hc).1
      rw [(hasDerivAt_crra h0).deriv]
      exact (Real.rpow_pos_of_pos h0 _).le

/-- **Randomness in the cost of default decides, for the auction of the paper.** The two cases of
`default_noise` with bid books, optimal decisions for every realisation of the taste shocks and zero
profit unit by unit: with a small cost shock there are two Markov equilibria with different prices
for the last units of debt, with a sufficiently spread-out cost shock there is exactly one. -/
theorem default_noise_source {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (hB0 : B 0 = 0)
    {κ β δ : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (R : Repeated (Fin (n + 2)) Unit (Fin 2)) (h : Fin 2 → ℝ) (p ρ ℓ ε : ℝ), 0 < p ∧ p < 1 ∧ 0 < ρ ∧ 0 < ℓ ∧ 0 < ε ∧
      R.debt = B ∧ R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      (∀ s x b, 1 ≤ R.y s - R.g s x - R.debt b) ∧ ∀ γ, 0 ≤ γ → γ < ε →
        (∀ ζ : Measure ℝ, IsProbabilityMeasure ζ → (∀ᵐ t ∂ζ, |t| < ρ) → ∫ t, t ∂ζ = 0 →
          ∃ (VR VR' : Fin 2 → Fin (n + 2) → ℝ) (VD VD' : Fin 2 → ℝ)
            (q q' : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
            (o o' : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
            R.RandomCostSource h 0 0 ζ (Measure.pi fun _ => gumbel κ) (crra γ) VR VD q o ∧
            R.RandomCostSource h 0 0 ζ (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' q' o' ∧
            ∀ s i t c c', B (Fin.castSucc (Fin.last n)) < t → t ≤ B (Fin.last (n + 1)) →
              (q s i).bid.IsPriceAt t c → (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ * (1 - p)) ∧
        ∀ ζ : Measure ℝ, IsProbabilityMeasure ζ → Integrable (fun t : ℝ => t) ζ →
          (∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a)) →
          (∃ VR VD, ∃ (q : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
              (o : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
            R.RandomCostSource h 0 0 ζ (Measure.pi fun _ => gumbel κ) (crra γ) VR VD q o) ∧
          ∀ VR VR' VD VD' (q q' : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
            (o o' : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
            R.RandomCostSource h 0 0 ζ (Measure.pi fun _ => gumbel κ) (crra γ) VR VD q o →
            R.RandomCostSource h 0 0 ζ (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' q' o' →
            VR = VR' ∧ VD = VD' ∧
            (∀ s b, law (Measure.pi fun _ => gumbel κ) (o s b) = law (Measure.pi fun _ => gumbel κ) (o' s b)) ∧
            ∀ s b j t c c', 0 < t → t ≤ R.debt j → (q s b).bid.IsPriceAt t c → (q' s b).bid.IsPriceAt t c' →
              c = c' := by
  obtain ⟨h, p, ρ, hp0, hp1, hρ, -, ε, hε, H⟩ := grid_core hB hB0 hκ hβ hβ1 hδ hδ1
  set T := B (Fin.last (n + 1)) with hT
  have hT0 : 0 < T := by rw [hT, ← hB0]; exact hB Fin.last_pos
  have hr : ∀ j, 0 ≤ B j ∧ B j ≤ T := fun j =>
    ⟨by rw [← hB0]; exact hB.monotone (Fin.zero_le j), hB.monotone (Fin.le_last j)⟩
  have h1β : 0 < 1 - β := by linarith
  refine ⟨grid B hB β δ (1 + T) p hδ hp0.le hp1.le, h, p, ρ, (1 - β) / (4 * δ * (2 * T) * (κ * (2 * T) + 2)), ε,
    hp0, hp1, hρ, by positivity, hε, rfl, rfl, rfl, rfl,
    fun s x b => grid_cons hB hδ hp0.le hp1.le s x b, fun γ g0 g1 => ?_⟩
  obtain ⟨hl, a, r, r', P, P', S1, S2⟩ := H γ g0 g1
  have hnet : ∀ s x, (grid B hB β δ (1 + T) p hδ hp0.le hp1.le).y s
      - (grid B hB β δ (1 + T) p hδ hp0.le hp1.le).g s x = 1 + T := fun _ _ => sub_zero _
  refine ⟨fun ζ hζ hs h0 => ?_, fun ζ hζ hi hc => ?_⟩
  · obtain ⟨π, m1⟩ := jointSol_random hB hB0 hδ hp0.le hp1.le S1 hs h0
    obtain ⟨π', m2⟩ := jointSol_random hB hB0 hδ hp0.le hp1.le S2 hs h0
    have an : ∀ {d r P}, JointSol B β δ (1 + T) p κ (crra γ) h d ρ a r P → ∀ s b, Antitone
        ((grid B hB β δ (1 + T) p hδ hp0.le hp1.le).stage (wv ζ (fun _ => r) a) (rp ζ (fun _ => r) a) s b).EQ :=
      fun S s b => by
        rw [(jointSol_values S hs h0).2]
        intro i j hij
        rw [grid_EQ hB hδ hp0.le hp1.le, grid_EQ hB hδ hp0.le hp1.le]
        exact S.anti hij
    obtain ⟨q, o, k1, k2⟩ := source_of_randomCost hκ m1 (an S1)
    obtain ⟨q', o', k1', k2'⟩ := source_of_randomCost hκ m2 (an S2)
    refine ⟨_, _, _, _, q, q', o, o', k1, k1', fun s i t c c' ht1 ht2 hq hq' => ?_⟩
    have hgl := ginc_last hB hB0
    have key : ∀ (V Q : Fin 2 → Fin (n + 2) → ℝ) (q : Quotes (Fin (n + 2))) (p' : Fin (n + 2) → ℝ),
        Quoted ((grid B hB β δ (1 + T) p hδ hp0.le hp1.le).stage V Q s i) q p' →
        ∀ c, q.bid.IsPriceAt t c → c = p' (Fin.last (n + 1)) := fun V Q q p' hQ c hc => by
      set E := (grid B hB β δ (1 + T) p hδ hp0.le hp1.le).stage V Q s i with hE
      have hiss : E.resid ≤ E.debt (Fin.last (n + 1)) := grid_issue hB hδ hp0.le hp1.le hB0 s i _
      have hu : units E (Fin.last (n + 1)) = B (Fin.last (n + 1)) := by
        rw [units_issue E hiss, hE, grid_resid]; show B _ - 0 = _; ring
      have hin : E.inc (Fin.last (n + 1)) = ginc B (Fin.last (n + 1)) := grid_inc hB hδ hp0.le hp1.le hB0 s i _
      have := (hQ (Fin.last (n + 1)) t (by
        rw [hu, hin, abs_of_nonneg (ginc_nonneg hB hB0 _), hgl, sub_sub_cancel]; exact ht1) (by rw [hu]; exact ht2)).1 hiss
      exact hc.unique this
    constructor
    · rw [key _ _ _ _ (k2 s i).1 c hq, S1.bid]
      simp only [bond_nev, mul_one]
      exact avg_const ⟨Fin.last (n + 1), by simp⟩ _ (fun _ _ => Real.exp_pos _) δ
    · rw [key _ _ _ _ (k2' s i).1 c' hq', S2.bid]
      have hs : (univ.filter (Fin.last (n + 1) ≤ ·) : Finset (Fin (n + 2))) = {Fin.last (n + 1)} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hj => le_antisymm (Fin.le_last j) hj, fun hj => hj ▸ le_rfl⟩
      rw [hs]; unfold avg
      rw [sum_singleton, sum_singleton, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      simp only [bond_top, ite_true]
  · refine random_cost_source (T := T) (m := 2) (ℓ := (1 - β) / (4 * δ * (2 * T) * (κ * (2 * T) + 2)))
      ⟨rfl, hr, hT0, two_pos, fun s x c hc c' hc' => ?_, hβ.le, hβ1, hδ1, le_rfl, zero_le_one, hi,
        by positivity, hc⟩ hκ (le_of_eq ?_) fun s x => ?_
    · rw [hnet] at hc hc'
      exact hl c ⟨by linarith [hc.1], by linarith [hc.2]⟩ c' ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    · show 4 * δ * _ * (2 * T) * (κ * (2 * T) + 2) = 1 - β
      field_simp
    · rw [hnet]; exact crra_monotoneOn (by linarith)

end OR02
