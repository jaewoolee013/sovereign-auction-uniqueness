import OR02GridDesign

/-!
# O-R02, two equilibria on every finite grid: the theorem
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

attribute [local irreducible] TT

/-- Value of default in closed form: `U` is the utility of autarky. -/
noncomputable def defv (β p U : ℝ) (h : Fin 2 → ℝ) (s : Fin 2) : ℝ :=
  U - h s + β * ((U - ((1 - p) * h 0 + p * h 1)) / (1 - β))

lemma defv_eq {β : ℝ} (hβ1 : β < 1) (p U : ℝ) (h : Fin 2 → ℝ) (s : Fin 2) :
    defv β p U h s = U - h s + β * ((1 - p) * defv β p U h 0 + p * defv β p U h 1) := by
  have : 1 - β ≠ 0 := by linarith
  unfold defv; field_simp; ring

lemma defv_sub {β : ℝ} (hβ1 : β < 1) (p U U' : ℝ) (h : Fin 2 → ℝ) (s : Fin 2) :
    defv β p U h s - defv β p U' h s = (U - U') / (1 - β) := by
  have : 1 - β ≠ 0 := by linarith
  unfold defv; field_simp; ring

lemma dtop_false {n : ℕ} (s : Fin 2) (i : Fin (n + 2)) :
    dtop n s i = false ↔ s = 1 ∧ i = Fin.last (n + 1) := by
  unfold dtop
  by_cases h1 : s = 1 <;> by_cases h2 : i = Fin.last (n + 1) <;> simp [h1, h2]

/-- Solution of the joint equations for the values `r` of repaying, the values `a` of default and the
bids `P`, under the default rule `d`, with a gap of at least `ρ` in every default decision. -/
structure JointSol {n : ℕ} (B : Fin (n + 2) → ℝ) (β δ y p κ : ℝ) (u : ℝ → ℝ) (h : Fin 2 → ℝ)
    (d : Fin 2 → Fin (n + 2) → Bool) (ρ : ℝ) (a : Fin 2 → ℝ) (r : Fin (n + 2) → ℝ)
    (P : Fin (n + 2) → Fin (n + 2) → ℝ) : Prop where
  bids : ∀ i k, 0 ≤ P i k ∧ P i k ≤ 1
  anti : Antitone fun j => (1 - p) * gbond d 0 j + p * gbond d 1 j
  val : ∀ i, r i = emaxN (Measure.pi fun _ => gumbel κ) (fv B (ginc B) β y p d u a r (P i) i)
  bid : ∀ i k, P i k = avg (univ.filter (k ≤ ·))
    (fun j => Real.exp (κ * fv B (ginc B) β y p d u a r (P i) i j))
    (fun j => δ * ((1 - p) * gbond d 0 j + p * gbond d 1 j))
  dft : ∀ s, a s = u y - h s + β * ((1 - p) * a 0 + p * a 1)
  gap : ∀ s i, (d s i = true → a s + ρ ≤ r i) ∧ (d s i = false → r i + ρ ≤ a s)

/-- **Two solutions of the joint equations on every finite grid**, with a common gap `ρ`. -/
theorem grid_core {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (hB0 : B 0 = 0)
    {κ β δ : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (h : Fin 2 → ℝ) (p ρ : ℝ), 0 < p ∧ p < 1 ∧ 0 < ρ ∧
      (emaxN (Measure.pi fun _ : Fin (n + 2) => gumbel κ) (fun j => (δ - β) * B j)
        < (1 - β) * B (Fin.last (n + 1)) → ∀ s, 0 < h s) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → Lip2 (B (Fin.last (n + 1))) (crra γ) ∧
        ∃ (a : Fin 2 → ℝ) (r r' : Fin (n + 2) → ℝ) (P P' : Fin (n + 2) → Fin (n + 2) → ℝ),
          JointSol B β δ (1 + B (Fin.last (n + 1))) p κ (crra γ) h (dnev n) ρ a r P ∧
          JointSol B β δ (1 + B (Fin.last (n + 1))) p κ (crra γ) h (dtop n) ρ a r' P' := by
  set M : Measure (Fin (n + 2) → ℝ) := Measure.pi fun _ => gumbel κ with hM
  set top := Fin.last (n + 1) with htop
  set T := B top with hT
  have hlast : (0 : Fin (n + 2)) < top := Fin.last_pos
  have hT0 : 0 < T := by rw [hT, ← hB0]; exact hB hlast
  have hr : ∀ j, 0 ≤ B j ∧ B j ≤ T := fun j =>
    ⟨by rw [← hB0]; exact hB.monotone (Fin.zero_le j), hB.monotone (Fin.le_last j)⟩
  have hgl := ginc_last hB hB0
  have hg : 0 < ginc B top := by rw [hgl, sub_pos]; exact hB (Fin.castSucc_lt_last _)
  have hprev : ∀ j, j ≠ top → B j ≤ T - ginc B top := fun j hj => by
    rw [hgl, ← hT, sub_sub_cancel]
    refine hB.monotone ?_
    have h1 : (j : ℕ) < n + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hj (Fin.ext h)
    exact Nat.lt_succ_iff.1 h1
  have hint : ∀ j, Integrable (fun ε : Fin (n + 2) → ℝ => ε j) M :=
    fun j => integrable_coordinate (integrable_gumbel κ) j
  have hpos : ∀ v j, 0 < choiceLaw M v j := fun v j => by
    rw [hM, choiceLaw_gumbel hκ (n + 1)]; exact logit_pos _ _ _
  obtain ⟨p, K, a0, a1, τ, z1, z2, hp0, hp1, hK0, hτ, H1, H2, hz1, hz2, hm, hmt, hcost⟩ :=
    grid_design hB0 (ginc_nonneg hB hB0) (ginc_sum hB hB0) hT hT0 hr hg hprev hκ hβ hβ1 hδ hδ1 hint hpos
  have h1β : 0 < 1 - β := by linarith
  set y := 1 + T with hy
  set h : Fin 2 → ℝ := ![T + β * ((1 - p) * a0 + p * a1) - a0, T + β * ((1 - p) * a0 + p * a1) - a1] with hh
  set u0 : ℝ → ℝ := fun c => c - 1 with hu0
  have huy : u0 y = T := by simp only [hu0, hy]; ring
  have hD0 : defv β p (u0 y) h 0 = a0 := by
    rw [huy]; unfold defv; simp only [hh, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have hD1 : defv β p (u0 y) h 1 = a1 := by
    rw [huy]; unfold defv; simp only [hh, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have hDv : defv β p (u0 y) h = ![a0, a1] := by
    funext s; fin_cases s
    · exact hD0
    · exact hD1
  -- small risk aversion
  set e := τ / 4 with he
  have he0 : 0 < e := by positivity
  obtain ⟨ε₁, hε₁, hclose⟩ := crra_close (A := 1 + 2 * T) (by linarith) (η := (1 - β) / 2 * e) (by positivity)
  obtain ⟨ε₂, hε₂, hlip⟩ := crra_linearLimit (a := 1) (b := 1 + 2 * T) one_pos 1 one_pos
  refine ⟨h, p, 2 * e, hp0, hp1, by positivity, fun hgp s => ?_, min ε₁ ε₂, lt_min hε₁ hε₂, fun γ g0 g1 => ?_⟩
  · obtain ⟨c0, c1⟩ := hcost hgp
    fin_cases s
    · exact c0
    · exact c1
  have hc := hclose γ g0 (g1.trans_le (min_le_left _ _))
  have hl : Lip2 T (crra γ) := fun c hc c' hc' => by
    have h1 := hlip γ g0 (g1.trans_le (min_le_right _ _)) c hc c' hc'
    unfold Economy.bend at h1
    have h2 : crra γ c - crra γ c' = (crra γ c - 1 * c - (crra γ c' - 1 * c')) + (c - c') := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hyc : |crra γ y - u0 y| ≤ (1 - β) / 2 * e := hc y ⟨by linarith, by linarith⟩
  set a := defv β p (crra γ y) h with ha
  have hac : ∀ s, |a s - ![a0, a1] s| ≤ e := fun s => by
    rw [← hDv, ha, defv_sub hβ1, abs_div, abs_of_pos h1β, div_le_iff₀ h1β]
    have : 0 ≤ (1 - β) * e := by positivity
    linarith
  -- exact solutions near the risk-neutral ones
  set q1 : Fin (n + 2) → ℝ := fun _ => δ with hq1
  set q2 : Fin (n + 2) → ℝ := fun j => δ * if j = top then 1 - p else 1 with hq2
  have fix : ∀ (d : Fin 2 → Fin (n + 2) → Bool) (q : Fin (n + 2) → ℝ),
      StepData B (ginc B) β y p κ K T (δ * p) M q → ∀ z0,
      TT B (ginc B) β y p κ K d M q u0 ![a0, a1] z0 = z0 →
      ∃ z, TT B (ginc B) β y p κ K d M q (crra γ) a z = z ∧ ∀ i, |z.1 i - z0.1 i| ≤ e := by
    intro d q H z0 hz0
    have hcon := TT_contracting H d hl a
    refine ⟨hcon.fixedPoint _, hcon.fixedPoint_isFixedPt, fun i => ?_⟩
    have := TT_stable H d hl he0.le hc hac hcon.fixedPoint_isFixedPt hz0
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans ((le_max_left _ _).trans this)
  obtain ⟨w1, hw1, hn1⟩ := fix (dnev n) q1 H1 z1 (hz1 _)
  obtain ⟨w2, hw2, hn2⟩ := fix (dtop n) q2 H2 z2 hz2
  have hb : ∀ (q : Fin (n + 2) → ℝ), (∀ j, 0 ≤ q j ∧ q j ≤ 1) → ∀ (f : Fin (n + 2) → ℝ) (k : Fin (n + 2)),
      0 ≤ avg (univ.filter (k ≤ ·)) (fun j => Real.exp (κ * f j)) q ∧
        avg (univ.filter (k ≤ ·)) (fun j => Real.exp (κ * f j)) q ≤ 1 := fun q hq f k =>
    avg_mem ⟨k, by simp⟩ _ _ (fun _ _ => Real.exp_pos _) fun j _ => hq j
  have hq1b : ∀ j, 0 ≤ q1 j ∧ q1 j ≤ 1 := fun _ => ⟨hδ.le, hδ1⟩
  have hq2b : ∀ j, 0 ≤ q2 j ∧ q2 j ≤ 1 := fun j => by
    simp only [hq2]; split_ifs <;> constructor <;> nlinarith
  have hq1e : (fun j => δ * ((1 - p) * gbond (dnev n) 0 j + p * gbond (dnev n) 1 j)) = q1 := by
    funext j; rw [bond_nev, mul_one]
  have hq2e : (fun j => δ * ((1 - p) * gbond (dtop n) 0 j + p * gbond (dtop n) 1 j)) = q2 := by
    funext j; rw [bond_top]
  have A0 := abs_le.1 (hac 0)
  have A1 := abs_le.1 (hac 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at A0 A1
  have hτ' : τ = 4 * e := by rw [he]; ring
  refine ⟨hl, a, w1.1, w2.1, fun i k => w1.2 i k / K, fun i k => w2.2 i k / K, ⟨fun i k => ?_, fun i j _ => ?_,
    TT_val hw1, fun i k => ?_, defv_eq hβ1 _ _ _, fun s i => ?_⟩, ⟨fun i k => ?_, fun i j hij => ?_,
    TT_val hw2, fun i k => ?_, defv_eq hβ1 _ _ _, fun s i => ?_⟩⟩
  · rw [TT_bid hK0 hw1 i k]; exact hb q1 hq1b _ k
  · simp only [bond_nev]; exact le_rfl
  · rw [hq1e]; exact TT_bid hK0 hw1 i k
  · have h1 := abs_le.1 (hn1 i)
    have h2 := hm i
    refine ⟨fun _ => ?_, fun hf => by simp [dnev] at hf⟩
    fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue]; linarith [h1.1, h2.1, A0.2]
    · simp only [Fin.mk_one, Fin.isValue]; linarith [h1.1, h2.2.1, A1.2]
  · rw [TT_bid hK0 hw2 i k]; exact hb q2 hq2b _ k
  · simp only [bond_top]
    split_ifs with c1 c2 c2
    · exact le_rfl
    · linarith
    · subst c2; exact absurd (le_antisymm (Fin.le_last j) hij) c1
    · exact le_rfl
  · rw [hq2e]; exact TT_bid hK0 hw2 i k
  · have h1 := abs_le.1 (hn2 i)
    have h2 := hm i
    by_cases hsi : s = 1 ∧ i = top
    · obtain ⟨rfl, rfl⟩ := hsi
      rw [dtop_last]
      exact ⟨fun hf => by simp at hf, fun _ => by linarith [h1.2, A1.1]⟩
    · have hd : dtop n s i = true := by
        rw [← Bool.not_eq_false, dtop_false]; exact hsi
      rw [hd]
      refine ⟨fun _ => ?_, fun hf => by simp at hf⟩
      fin_cases s
      · simp only [Fin.zero_eta, Fin.isValue]; linarith [h1.1, h2.2.2.1, A0.2]
      · have hi : i ≠ top := fun hi => hsi ⟨rfl, hi⟩
        simp only [Fin.mk_one, Fin.isValue]; linarith [h1.1, h2.2.2.2 hi, A1.2]

/-- For given continuation values the auctions on the grid have one equilibrium at small risk aversion. -/
lemma grid_static {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (hB0 : B 0 = 0)
    {κ β δ p : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∀ V Q : Fin 2 → Fin (n + 2) → ℝ, (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ 1) → ∀ s b,
      ∃! e : (Fin (n + 2) → ℝ) × (Unit → Fin (n + 2) → ℝ),
        IsEquilibrium ((grid B hB β δ (1 + B (Fin.last (n + 1))) p hδ hp0.le hp1.le).stage V Q s b)
          (logit κ) (crra γ) e.1 e.2 := by
  set T := B (Fin.last (n + 1)) with hT
  set y := 1 + T with hy
  have hr : ∀ j, 0 ≤ B j ∧ B j ≤ T := fun j =>
    ⟨by rw [← hB0]; exact hB.monotone (Fin.zero_le j), hB.monotone (Fin.le_last j)⟩
  set R := grid B hB β δ y p hδ hp0.le hp1.le with hR
  exact R.stage_threshold (B := 1) hκ.le zero_le_one zero_le_one
    (crra_linearLimit (a := 1) (b := 1 + 2 * T) one_pos) fun s b P hP x j => by
      have hP' : ∀ k, 0 ≤ P k ∧ P k ≤ 1 := fun k => ⟨(hP k).1, (hP k).2.trans (by
        show δ * 1 ≤ 1; linarith)⟩
      have hc : (R.stage 0 0 s b).cons P x j = y - B b + rv (ginc B) P j := by
        have h2 : (R.stage 0 0 s b).cons P x j = y - 0 - B b + (R.stage 0 0 s b).revenue P j := rfl
        rw [h2, hR, grid_revenue hB hδ hp0.le hp1.le hB0, sub_zero]
        unfold rv
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [min_eq_right (hP' k).2, max_eq_right (hP' k).1]
      rw [hc]
      have h1 := rv_mem (ginc_nonneg hB hB0) (ginc_sum hB hB0) P j
      constructor <;> linarith [h1.1, h1.2, (hr b).1, (hr b).2, (hr j).1, (hr j).2]

/-- Income covers the largest debt and leaves one unit, so consumption is at least one when nothing is
borrowed; bids are nonnegative. -/
lemma grid_cons {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) {β δ p : ℝ} (hδ : 0 < δ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (s : Fin 2) (x : Unit) (b : Fin (n + 2)) :
    1 ≤ (grid B hB β δ (1 + B (Fin.last (n + 1))) p hδ hp0 hp1).y s
      - (grid B hB β δ (1 + B (Fin.last (n + 1))) p hδ hp0 hp1).g s x
      - (grid B hB β δ (1 + B (Fin.last (n + 1))) p hδ hp0 hp1).debt b := by
  show 1 ≤ 1 + B (Fin.last (n + 1)) - 0 - B b
  linarith [hB.monotone (Fin.le_last b)]

/-- **Two Markov equilibria on every finite grid.** Take any finite set of debt levels `0 = B 0 < B 1 <
… < B (n + 1)`, logit shocks of any scale `1 / κ`, `0 < β < 1` and `0 < δ ≤ 1`. There is an economy
of the infinite-horizon model with one-period debt on this grid, two public states drawn independently
over time, and permanent exclusion after default, and one `ε > 0` such that for every CRRA
coefficient `γ ∈ [0, ε)`:
* for all continuation values `V` and all `Q` with values in `[0, 1]` every auction has exactly one
  equilibrium;
* the infinite-horizon model has two Markov equilibria. In the first there is no default. In the
  second the government defaults in the second state when it owes the largest amount, and only then.
  The last increment of debt sells at `δ` in the first and at `δ (1 - p)` in the second.
Consumption is at least one at all nonnegative bids. The costs of default are positive if the expected gain from market access under risk neutrality is
below `(1 - β) B (n + 1)`. -/
theorem grid_multiplicity {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (hB0 : B 0 = 0)
    {κ β δ : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (R : Repeated (Fin (n + 2)) Unit (Fin 2)) (h : Fin 2 → ℝ) (p : ℝ), 0 < p ∧ p < 1 ∧ R.debt = B ∧
      R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧ (∀ s x b, 1 ≤ R.y s - R.g s x - R.debt b) ∧
      (emaxN (Measure.pi fun _ : Fin (n + 2) => gumbel κ) (fun j => (δ - β) * B j)
        < (1 - β) * B (Fin.last (n + 1)) → ∀ s, 0 < h s) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        (∀ V Q : Fin 2 → Fin (n + 2) → ℝ, (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ 1) → ∀ s b,
          ∃! e : (Fin (n + 2) → ℝ) × (Unit → Fin (n + 2) → ℝ),
            IsEquilibrium (R.stage V Q s b) (logit κ) (crra γ) e.1 e.2) ∧
        ∃ (VR VR' : Fin 2 → Fin (n + 2) → ℝ) (VD VD' : Fin 2 → ℝ) (d d' : Fin 2 → Fin (n + 2) → Bool)
          (Q Q' : Fin 2 → Fin (n + 2) → ℝ) (q q' : Fin 2 → Fin (n + 2) → Quotes (Fin (n + 2)))
          (o o' : Fin 2 → Fin (n + 2) → Unit → (Fin (n + 2) → ℝ) → Outcome (Fin (n + 2)) (Fin (n + 2))),
          R.Markov h (Measure.pi fun _ => gumbel κ) (crra γ) VR VD d Q q o ∧
          R.Markov h (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' d' Q' q' o' ∧
          (∀ s i, d s i = true) ∧ (∀ s i, d' s i = false ↔ s = 1 ∧ i = Fin.last (n + 1)) ∧
          ∀ s i t c c', B (Fin.castSucc (Fin.last n)) < t → t ≤ B (Fin.last (n + 1)) →
            (q s i).bid.IsPriceAt t c → (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ * (1 - p) := by
  obtain ⟨h, p, ρ, hp0, hp1, hρ, hcost, ε₁, hε₁, H⟩ := grid_core hB hB0 hκ hβ hβ1 hδ hδ1
  obtain ⟨ε₂, hε₂, hstat⟩ := grid_static (β := β) hB hB0 hκ hδ hδ1 hp0 hp1
  refine ⟨grid B hB β δ (1 + B (Fin.last (n + 1))) p hδ hp0.le hp1.le, h, p, hp0, hp1, rfl, rfl, rfl, rfl,
    fun s x b => grid_cons hB hδ hp0.le hp1.le s x b, hcost,
    min ε₁ ε₂, lt_min hε₁ hε₂, fun γ g0 g1 => ⟨hstat γ g0 (g1.trans_le (min_le_right _ _)), ?_⟩⟩
  obtain ⟨-, a, r, r', P, P', S1, S2⟩ := H γ g0 (g1.trans_le (min_le_left _ _))
  have weak : ∀ {d r P}, JointSol B β δ (1 + B (Fin.last (n + 1))) p κ (crra γ) h d ρ a r P →
      ∀ s i, (d s i = true → a s ≤ r i) ∧ (d s i = false → r i ≤ a s) := fun S s i =>
    ⟨fun hd => by linarith [(S.gap s i).1 hd], fun hd => by linarith [(S.gap s i).2 hd]⟩
  obtain ⟨qa, oa, m1, m2⟩ := grid_markov hB hδ hp0.le hp1.le hB0 hκ S1.bids S1.anti S1.val S1.bid S1.dft (weak S1)
  obtain ⟨qb, ob, n1, n2⟩ := grid_markov hB hδ hp0.le hp1.le hB0 hκ S2.bids S2.anti S2.val S2.bid S2.dft (weak S2)
  have hgl := ginc_last hB hB0
  refine ⟨_, _, _, _, dnev n, dtop n, _, _, qa, qb, oa, ob, m1, n1, fun _ _ => rfl, dtop_false,
    fun s i t c c' ht1 ht2 hq hq' => ⟨?_, ?_⟩⟩
  · have ht : B (Fin.last (n + 1)) - ginc B (Fin.last (n + 1)) < t := by rw [hgl, sub_sub_cancel]; exact ht1
    rw [m2 s i _ t c ht ht2 hq, S1.bid]
    simp only [bond_nev, mul_one]
    exact avg_const ⟨Fin.last (n + 1), by simp⟩ _ (fun _ _ => Real.exp_pos _) δ
  · have ht : B (Fin.last (n + 1)) - ginc B (Fin.last (n + 1)) < t := by rw [hgl, sub_sub_cancel]; exact ht1
    rw [n2 s i _ t c' ht ht2 hq', S2.bid]
    have hs : (univ.filter (Fin.last (n + 1) ≤ ·) : Finset (Fin (n + 2))) = {Fin.last (n + 1)} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => le_antisymm (Fin.le_last j) hj, fun hj => hj ▸ le_rfl⟩
    rw [hs]; unfold avg
    rw [sum_singleton, sum_singleton, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    simp only [bond_top, ite_true]

end OR02
