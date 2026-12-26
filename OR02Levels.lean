import OR02Wide

/-!
# O-R02, how many debt levels does the counterexample need?

For independent shocks with a law that does not give logit choice, three auction equilibria exist
in a two-period economy with endogenous default for every number of debt levels from three on.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OR02

open OR01

/-- Three equilibria of the two-period economy with the default rule `T.rule`; every debt level is
chosen with positive probability, and the first `t₀` units are sold at different prices. -/
def ThreeOutcomes {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]
    (T : TwoPeriod ι X S) (M : Measure (ι → ℝ)) (u : ℝ → ℝ) : Prop :=
  ∃ (q : Fin 3 → Quotes ι) (o : Fin 3 → X → (ι → ℝ) → Outcome ι ι),
    (∀ i, T.Equilibrium M u T.rule (q i) (o i)) ∧ (∀ i x j, 0 < law M (o i) x j) ∧
    ∃ t₀ > 0, (∃ j, t₀ ≤ T.debt j) ∧ ∀ i i', i ≠ i' → ∀ t, 0 < t → t ≤ t₀ → ∀ c c',
      (q i).bid.IsPriceAt t c → (q i').bid.IsPriceAt t c' → c ≠ c'

lemma three_roots {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc 0 1))
    (h01 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < g ρ ∧ g ρ < 1) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) (h1 : g a < a) (h2 : b < g b) :
    ∃ x : Fin 3 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1 ∧ g (x i) = x i) ∧ StrictMono x := by
  have hd : ContinuousOn (fun ρ => g ρ - ρ) (Set.Icc 0 1) := hc.sub continuousOn_id
  have key : ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → ContinuousOn (fun ρ => g ρ - ρ) (Set.Icc l r) :=
    fun l r h0 _ h1 => hd.mono (Set.Icc_subset_Icc h0 h1)
  have m0 := h01 0 ⟨le_rfl, zero_le_one⟩
  have m1 := h01 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo' ha.le (key 0 a le_rfl ha.le (by linarith))
    (show (0 : ℝ) ∈ Set.Ioo (g a - a) (g 0 - 0) from ⟨by linarith, by linarith [m0.1]⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hab.le (key a b ha.le hab.le hb.le)
    (show (0 : ℝ) ∈ Set.Ioo (g a - a) (g b - b) from ⟨by linarith, by linarith⟩)
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo' hb.le (key b 1 (by linarith) hb.le le_rfl)
    (show (0 : ℝ) ∈ Set.Ioo (g 1 - 1) (g b - b) from ⟨by linarith [m1.2], by linarith⟩)
  simp only at ex ey ez
  refine ⟨![x, y, z], fun i => ?_, ?_⟩
  · have X : x ∈ Set.Icc (0 : ℝ) 1 ∧ g x = x := ⟨⟨hx.1.le, by linarith [hx.2]⟩, by linarith⟩
    have Y : y ∈ Set.Icc (0 : ℝ) 1 ∧ g y = y :=
      ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith⟩
    have Z : z ∈ Set.Icc (0 : ℝ) 1 ∧ g z = z := ⟨⟨by linarith [hz.1], hz.2.le⟩, by linarith⟩
    fin_cases i
    exacts [X, Y, Z]
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · simpa using hx.2.trans hy.1
    · simpa using hy.2.trans hz.1

/-- Probability of level `1` given that level `1` or level `2` is chosen, with `n` levels below. -/
noncomputable def shareN {n : ℕ} (P : ChoiceLaw (Fin (n + 3))) (v : Fin (n + 3) → ℝ) : ℝ :=
  P v (Fin.natAdd n 1) / (P v (Fin.natAdd n 1) + P v (Fin.natAdd n 2))

lemma shareN_mem {n : ℕ} {P : ChoiceLaw (Fin (n + 3))} (hpos : ∀ v j, 0 < P v j)
    (v : Fin (n + 3) → ℝ) : 0 < shareN P v ∧ shareN P v < 1 := by
  have h1 := hpos v (Fin.natAdd n 1); have h2 := hpos v (Fin.natAdd n 2)
  unfold shareN
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

namespace WideParams

variable (A : WideParams) (n : ℕ)

lemma sum_accept_right (u : ℝ → ℝ) (k : Fin 3) (F : Fin (n + 3) → ℝ) :
    ∑ j ∈ (A.eco n u).accept (Fin.natAdd n k), F j
      = ∑ j : Fin 3, if k ≤ j then F (Fin.natAdd n j) else 0 := by
  have h : ∑ j ∈ (A.eco n u).accept (Fin.natAdd n k), F j
      = ∑ j, if j ∈ (A.eco n u).accept (Fin.natAdd n k) then F j else 0 := by simp
  rw [h, Fin.sum_univ_add]
  simp only [A.mem_left_right n, A.mem_right_right n, ite_false, sum_const_zero, zero_add]

/-- A share `ρ` that reproduces itself gives an equilibrium on the grid. The utility function `w` of
period 2 may differ from `u`, so the statement also covers fixed continuation values. -/
lemma grid_equilibrium {P : ChoiceLaw (Fin (n + 3))} (hpos : ∀ v j, 0 < P v j) (w u : ℝ → ℝ) {ρ : ℝ}
    (hρ : shareN P ((A.eco n w).val u (A.bids n 0 ρ) ()) = ρ) :
    ∃ p0, IsEquilibrium (A.eco n w) P u (A.bids n p0 ρ)
      (fun _ j => P ((A.eco n w).val u (A.bids n 0 ρ) ()) j) := by
  set v := (A.eco n w).val u (A.bids n 0 ρ) () with hv
  have a0 := hpos v (Fin.natAdd n 0)
  have a1 := hpos v (Fin.natAdd n 1)
  have a2 := hpos v (Fin.natAdd n 2)
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 * (P v (Fin.natAdd n 0) + P v (Fin.natAdd n 1) + P v (Fin.natAdd n 2))
      = A.δ * (P v (Fin.natAdd n 0) + P v (Fin.natAdd n 1) * A.k1 + P v (Fin.natAdd n 2) * A.k2) :=
    ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hval : (A.eco n w).val u (A.bids n p0 ρ) () = v := by
    refine val_congr (fun k hk => ?_) u ()
    revert hk
    refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) k
    · rw [bids_left, bids_left]
    · rw [bids_right, bids_right]
      fin_cases i
      · exact absurd (A.wide_inc n w).1 hi
      · rfl
      · rfl
  refine ⟨p0, ⟨fun x j => by rw [show x = () from rfl, hval], fun k => ?_⟩⟩
  have hμ : ∀ F : Unit → ℝ, ∑ x, (A.eco n w).μ x * F x = F () := fun F => by
    simp [eco, wide, TwoPeriod.auction]
  rw [hμ, hμ]
  show _ = A.δ * _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [bids_left]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    revert hj
    refine Fin.addCases (fun l _ => ?_) (fun l hl => ?_) j
    · rw [wide_EQ, Fin.append_left, mul_one]
    · exact absurd hl (A.mem_right_left n w l i)
  · rw [bids_right, sum_accept_right, sum_accept_right, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [wide_EQ, Fin.append_right]
    unfold shareN at hρ
    rw [div_eq_iff (by positivity)] at hρ
    fin_cases i
    · simp; linear_combination hp0
    · simp; linear_combination A.δ * (A.k2 - A.k1) * hρ
    · simp; ring

lemma continuous_bids : Continuous fun ρ => A.bids n 0 ρ := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [bids_left]; exact continuous_const
  · simp only [bids_right]
    fin_cases i <;> simp <;> fun_prop

/-- From three self-reproducing shares to three equilibria of the paper's auction. -/
lemma outcomes_of_roots {M : Measure (Fin (n + 3) → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ} (hd : (A.wide n).Optimal u (A.wide n).rule)
    {x : Fin 3 → ℝ} (hx : ∀ i, shareN (choiceLaw M) ((A.eco n u).val u (A.bids n 0 (x i)) ()) = x i)
    (hm : StrictMono x) : ThreeOutcomes (A.wide n) M u := by
  choose p0 H using fun i => A.grid_equilibrium n hpos u u (hx i)
  choose q o h6 h7 h8 using fun i => grid_to_source hties (H i)
    (price_order_of_antitone (H i) (fun _ _ => hpos _ _) ((A.wide n).rule_antitone u))
  have hi := (A.wide_inc n u).2.1
  have hs := A.wide_side_right n u 1
  have hd1 : (A.eco n u).debt (Fin.natAdd n 1) = A.n1 := A.wide_debt_right n 1
  have hu1 : units (A.eco n u) (Fin.natAdd n 1) = A.n1 := by
    rw [units_issue _ hs, wide_resid, sub_zero, hd1]
  have hq : ∀ i t, 0 < t → t ≤ A.n1 →
      (q i).bid.IsPriceAt t (A.δ * (A.k2 + (A.k1 - A.k2) * x i)) := fun i t h0 h' => by
    have := (h7 i (Fin.natAdd n 1) t (by rw [hu1, hi, abs_of_pos A.h1]; linarith)
      (by rw [hu1]; exact h')).1 hs
    rw [bids_right] at this
    exact this
  refine ⟨q, o, fun i => ⟨hd, h6 i⟩, fun i y j => ?_, A.n1, A.h1,
    ⟨Fin.natAdd n 1, by rw [wide_debt_right]; simp⟩, fun i i' hii t h0 h' c c' hc hc' => ?_⟩
  · rw [h8 i]; exact hpos _ _
  · rw [hc.unique (hq i t h0 h'), hc'.unique (hq i' t h0 h')]
    intro h
    have h9 := mul_left_cancel₀ A.hδ.ne' h
    have h10 : (A.k1 - A.k2) * x i = (A.k1 - A.k2) * x i' := by linarith
    exact hii (hm.injective (mul_left_cancel₀ (sub_pos.2 A.h4).ne' h10))

/-- Two points of the choice problem at which the share of the medium debt level rises give three
equilibria for all small risk aversion, with `n` savings levels in the grid. -/
theorem three_of_crossing {M : Measure (Fin (n + 3) → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {a b s1 s2 D : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (e1 : A.δ * (A.k2 + (A.k1 - A.k2) * a) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = s1)
    (e2 : A.δ * (A.k2 + (A.k1 - A.k2) * b) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = s2)
    (e3 : A.δ * A.k2 * A.n2 - A.β * (A.k2 * A.n2 + (A.k1 - A.k2) * A.τ2) = D)
    (r1 : shareN (choiceLaw M) (Fin.append
      (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, s1, s1 + D]) < a)
    (r2 : b < shareN (choiceLaw M) (Fin.append
      (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, s2, s2 + D]))
    {U : ℝ → ℝ → ℝ} (hU : LinearLimit U 1 (Set.Icc 1 (A.top n))) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ThreeOutcomes (A.wide n) M (U γ) := by
  have hβ := A.hβ
  have hsc : Continuous fun v => shareN (choiceLaw M) v :=
    (continuous_choiceLaw hties _).div ((continuous_choiceLaw hties _).add
      (continuous_choiceLaw hties _)) fun v => (add_pos (hpos _ _) (hpos _ _)).ne'
  have hshift : ∀ v (c : ℝ), shareN (choiceLaw M) (fun i => v i + c) = shareN (choiceLaw M) v :=
    fun v c => by unfold shareN; simp only [choiceLaw_add_const]
  have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
  set lin := fun ρ => (A.eco n fun c => c).val (fun c => c) (A.bids n 0 ρ) () with hlin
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
  have hLp : 0 < A.top n := by
    have := A.top_ge n; have := A.h1; have := A.h2; have := A.hK
    have : 0 ≤ (n : ℝ) * A.K := by positivity
    linarith
  set L := A.top n with hL
  have hL1 : 1 ≤ L := by
    have := A.top_ge n; have := A.h1; have := A.h2; have := A.hK
    have : 0 ≤ (n : ℝ) * A.K := by positivity
    linarith
  set η := min (1 / 2) (τ / (2 * (1 + A.β) * L)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : (1 + A.β) * (η * L) < τ := by
    have : η * (2 * (1 + A.β) * L) ≤ τ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  obtain ⟨ε, hε, h⟩ := hU η hη0
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hN := h γ g0 g1
  have hmono : MonotoneOn (U γ) (Set.Icc 1 L) := by
    intro c hc c' hc' hcc
    have := (abs_le.1 (hN c' hc' c hc)).1
    rw [abs_of_nonneg (sub_nonneg.2 hcc)] at this
    unfold Economy.bend at this
    nlinarith
  have hcl : ∀ c ∈ Set.Icc 1 L, |U γ c - c - (U γ 1 - 1)| ≤ η * L := by
    intro c hc
    have := hN c hc 1 ⟨le_rfl, hL1⟩
    unfold Economy.bend at this
    rw [show U γ c - c - (U γ 1 - 1) = U γ c - 1 * c - (U γ 1 - 1 * 1) by ring]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
    rw [abs_of_nonneg (by linarith [hc.1])]; linarith [hc.2]
  have hopt : (A.wide n).Optimal (U γ) (A.wide n).rule := by
    have ht := A.top_ge n
    have hnK : 0 ≤ (n : ℝ) * A.K := mul_nonneg (Nat.cast_nonneg n) A.hK.le
    refine TwoPeriod.rule_optimal _ hmono (fun s => ?_) fun s j => ?_
    · have := A.out_range n s; exact ⟨this.1, by linarith [this.2]⟩
    · have := A.repay_range n s j; exact ⟨by linarith [this.1], this.2.trans ht⟩
  have hclose : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      dist (fun i => (A.eco n (U γ)).val (U γ) (A.bids n 0 ρ) () i + -((1 + A.β) * (U γ 1 - 1)))
        (lin ρ) < τ := by
    intro ρ hρ
    rw [dist_pi_lt_iff hτp]
    intro i
    rw [Real.dist_eq, ← sub_eq_add_neg]
    exact (A.near_val n hcl _ (A.bids_mem n hρ) i).trans_lt hη2
  have c1 : shareN (choiceLaw M) ((A.eco n (U γ)).val (U γ) (A.bids n 0 a) ()) < a := by
    rw [← hshift _ (-((1 + A.β) * (U γ 1 - 1)))]
    exact ka ((hclose a haI).trans_le (min_le_left _ _))
  have c2 : b < shareN (choiceLaw M) ((A.eco n (U γ)).val (U γ) (A.bids n 0 b) ()) := by
    rw [← hshift _ (-((1 + A.β) * (U γ 1 - 1)))]
    exact kb ((hclose b hbI).trans_le (min_le_right _ _))
  have hUc : ContinuousOn (U γ) (Set.Icc 1 L) := hN.continuousOn hη0.le
  have hcont : ContinuousOn (fun ρ => shareN (choiceLaw M)
      ((A.eco n (U γ)).val (U γ) (A.bids n 0 ρ) ())) (Set.Icc 0 1) := by
    refine hsc.comp_continuousOn (continuousOn_pi.2 fun j => ?_)
    refine ContinuousOn.add (hUc.comp ?_ fun ρ hρ => A.cons_range n _ _ (A.bids_mem n hρ) () j)
      continuousOn_const
    exact (continuous_const.add (((A.eco n (U γ)).continuous_revenue j).comp
      (A.continuous_bids n))).continuousOn
  obtain ⟨x, hx, hm⟩ := three_roots hcont (fun ρ _ => shareN_mem hpos _) ha hab hb c1 c2
  exact A.outcomes_of_roots n hties hpos hopt (fun i => (hx i).2) hm

end WideParams

/-- Three equilibria contradict uniqueness for small risk aversion. -/
lemma ThreeOutcomes.not_unique {n : ℕ} {T : TwoPeriod (Fin (n + 3)) Unit (Fin 3)}
    {M : Measure (Fin (n + 3) → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ γ, 0 ≤ γ → γ < ε → ThreeOutcomes T M (crra γ)) : ¬ SmallRiskUnique T M := by
  rintro ⟨ε', hε', h'⟩
  obtain ⟨q, o, k1, -, t₀, ht, ⟨j, hj⟩, k4⟩ := h 0 le_rfl hε
  have hs := (h' 0 le_rfl hε' _ _ _ _ _ _ (k1 0) (k1 1)).2
  have hres : (T.auction (crra 0) T.rule).resid = 0 := by
    show (1 - (1 : ℝ)) * T.due = 0; ring
  have hex : ∀ i, ∃ c, (q i).bid.IsPriceAt t₀ c := fun i => by
    refine Book.exists_priceAt ht ?_
    have := (k1 i).auction.covers_bid j
    rw [hres, sub_zero] at this
    exact hj.trans this
  obtain ⟨c, hc⟩ := hex 0
  obtain ⟨c', hc'⟩ := hex 1
  exact k4 0 1 (by decide) _ ht le_rfl c c' hc hc' (hs.2.1 _ c c' ⟨j, hj⟩ hc hc')

/-- Parameters of the economy and two points of its choice problem at which the share of the medium
debt level rises. The grid of savings is coarse, so the savings levels hardly matter. -/
lemma exists_design (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] (hne : ¬ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ) {β δ : ℝ} (hβ : 0 < β)
    (hβδ : β < δ) :
    ∃ A : WideParams, A.β = β ∧ A.δ = δ ∧ ∃ a b s1 s2 D : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      A.δ * (A.k2 + (A.k1 - A.k2) * a) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = s1 ∧
      A.δ * (A.k2 + (A.k1 - A.k2) * b) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = s2 ∧
      A.δ * A.k2 * A.n2 - A.β * (A.k2 * A.n2 + (A.k1 - A.k2) * A.τ2) = D ∧
      shareN (choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν)) (Fin.append
        (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, s1, s1 + D]) < a ∧
      b < shareN (choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν)) (Fin.append
        (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, s2, s2 + D]) := by
  have hδ : 0 < δ := hβ.trans hβδ
  have hP := iid_exchangeable ν
  have : ∃ D s1 s2 : ℝ, s1 ≤ s2 ∧
      Three.share (arum (iid ν)) ![0, s1, s1 + D] < Three.share (arum (iid ν)) ![0, s2, s2 + D] := by
    by_contra hcon
    push Not at hcon
    exact hne (hP.logit_of_antitone hcon)
  obtain ⟨D, s1, s2, hs, hr⟩ := this
  have hs' : s1 < s2 := lt_of_le_of_ne hs fun h => by rw [h] at hr; exact lt_irrefl _ hr
  obtain ⟨a, b, k1, k2, n1, n2, τ1, τ2, ha, hab, hb, h3, h4, h5, h1, h2, t1, t1', t2, t2', e1, e2,
    e3⟩ := exists_params (D := D) hβ hβδ hs' (Three.share_mem hP.pos _).1 hr
      (Three.share_mem hP.pos _).2
  have ha0 := (Three.share_mem hP.pos ![0, s1, s1 + D]).1.trans ha
  have hb1 := hb.trans (Three.share_mem hP.pos ![0, s2, s2 + D]).2
  -- a coarse grid of savings
  have hw : ∀ i : Fin n, Tendsto (fun K : ℕ => -((δ - β) * (((n : ℝ) - (i : ℕ)) * ((K : ℝ) + 1))))
      atTop atBot := by
    intro i
    have hc : 0 < (δ - β) * ((n : ℝ) - (i : ℕ)) :=
      mul_pos (sub_pos.2 hβδ) (one_pos.trans_le (steps_pos i))
    refine tendsto_neg_atTop_atBot.comp ?_
    have := (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
    refine this.congr fun K => by ring
  have hlim : ∀ v : Fin 3 → ℝ, Tendsto (fun K : ℕ => shareN
      (choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν)) (Fin.append
        (fun i : Fin n => -((δ - β) * (((n : ℝ) - (i : ℕ)) * ((K : ℝ) + 1)))) v))
      atTop (𝓝 (Three.share (arum (iid ν)) v)) := fun v =>
    (tendsto_drop ν hw v 1).div ((tendsto_drop ν hw v 1).add (tendsto_drop ν hw v 2))
      (add_pos (hP.pos v 1) (hP.pos v 2)).ne'
  obtain ⟨K, hK1, hK2⟩ := (((hlim ![0, s1, s1 + D]).eventually_lt_const ha).and
    ((hlim ![0, s2, s2 + D]).eventually_const_lt hb)).exists
  exact ⟨⟨(K : ℝ) + 1, β, δ, k1, k2, n1, n2, τ1, τ2, by positivity, hβ, hδ, h1, h2,
    h3, h4, h5, t1, t1', t2, t2'⟩, rfl, rfl, a, b, s1, s2, D, ha0, hab, hb1, e1, e2, e3, hK1, hK2⟩

/-- **Self-fulfilling prices with any number `n + 3` of debt levels.** The shocks to the levels are
independent draws from an atomless law of full support whose choice law for three alternatives is
not logit; the government is more impatient than the lenders. There is a two-period economy with
endogenous default, positive consumption and three equilibria for all small CRRA and CARA
coefficients. -/
theorem levels_multiplicity (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] (hne : ¬ ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ) {β δ : ℝ} (hβ : 0 < β)
    (hβδ : β < δ) :
    ∃ T : TwoPeriod (Fin (n + 3)) Unit (Fin 3), T.β = β ∧ T.δ = δ ∧ T.due = 0 ∧ T.Regular ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ThreeOutcomes T (Measure.pi fun _ : Fin (n + 3) => ν) (crra γ) ∧
        ThreeOutcomes T (Measure.pi fun _ : Fin (n + 3) => ν) (cara γ) := by
  have hν : ∀ a, ν {a} = 0 := fun a => measure_singleton a
  have hties := noTies_pi (ι := Fin (n + 3)) ν hν
  have hpos : ∀ v j, 0 < choiceLaw (Measure.pi fun _ : Fin (n + 3) => ν) v j :=
    choiceLaw_pos
  obtain ⟨A, rfl, rfl, a, b, s1, s2, D, ha0, hab, hb1, e1, e2, e3, hK1, hK2⟩ :=
    exists_design n ν hne hβ hβδ
  obtain ⟨ε₁, hε₁, k₁⟩ := A.three_of_crossing n hties hpos ha0 hab hb1 e1 e2 e3 hK1 hK2
    (U := crra) (crra_linearLimit one_pos)
  obtain ⟨ε₂, hε₂, k₂⟩ := A.three_of_crossing n hties hpos ha0 hab hb1 e1 e2 e3 hK1 hK2
    (U := cara) (cara_linearLimit _ _)
  refine ⟨A.wide n, rfl, rfl, rfl, ⟨fun s => ?_, fun s j => ?_, A.wide_no_tie n, fun p hp x j => ?_⟩,
    min ε₁ ε₂, lt_min hε₁ hε₂, fun γ g0 g1 => ⟨k₁ γ g0 (g1.trans_le (min_le_left _ _)),
      k₂ γ g0 (g1.trans_le (min_le_right _ _))⟩⟩
  · exact one_pos.trans_le (A.out_range n s).1
  · exact two_pos.trans_le (A.repay_range n s j).1
  · exact one_pos.trans_le (A.cons_range n _ p hp x j).1

end OR02
