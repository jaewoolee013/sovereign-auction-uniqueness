import OR01Family

/-!
# O-R02, finitely many periods: one threshold for every horizon

The auction of O-R01 is repeated, tomorrow's values come from tomorrow's equilibrium. With logit
shocks the smallness condition involves debt levels, spending and the range of the bond value, but
not the continuation value of the government. So one `ε > 0` serves every period and every horizon:
for `γ < ε` backward induction gives exactly one equilibrium path. Nothing is claimed about the
infinite horizon, where values and bond prices solve a fixed point problem.
-/

open Finset

namespace OR02

open OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

/-- Primitives of the repeated economy that do not depend on calendar time. -/
structure Repeated (ι X S : Type*) [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] where
  debt : ι → ℝ
  debt_mono : StrictMono debt
  /-- share of the debt that matures every period -/
  lam : ℝ
  y : S → ℝ
  g : S → X → ℝ
  μ : S → X → ℝ
  μ_pos : ∀ s x, 0 < μ s x
  μ_sum : ∀ s, ∑ x, μ s x = 1
  β : ℝ
  δ : ℝ
  δ_pos : 0 < δ
  /-- transition probabilities of the public state -/
  pr : S → S → ℝ
  pr_nonneg : ∀ s s', 0 ≤ pr s s'
  pr_sum : ∀ s, ∑ s', pr s s' = 1

/-- Bids and choice probabilities for every public state and every inherited debt level. -/
abbrev Plan (ι X S : Type*) := S → ι → (ι → ℝ) × (X → ι → ℝ)

namespace Repeated

variable (R : Repeated ι X S)

/-- The auction in state `s` with inherited debt `b`, given tomorrow's values. -/
def stage (V Q : S → ι → ℝ) (s : S) (b : ι) : Economy ι X S where
  debt := R.debt
  debt_mono := R.debt_mono
  b0 := R.debt b
  lam := R.lam
  y := R.y s
  g := R.g s
  μ := R.μ s
  μ_pos := R.μ_pos s
  μ_sum := R.μ_sum s
  β := R.β
  δ := R.δ
  δ_pos := R.δ_pos
  prS := R.pr s
  prS_nonneg := R.pr_nonneg s
  prS_sum := R.pr_sum s
  V := V
  Q := Q

/-- How today's values follow from tomorrow's values and today's equilibrium with `t` periods to
go, for instance through a default decision. -/
abbrev Update (ι X S : Type*) :=
  ℕ → (S → ι → ℝ) → (S → ι → ℝ) → Plan ι X S → (S → ι → ℝ) × (S → ι → ℝ)

/-- Equilibrium with `t` periods to go for every `t`. The equilibrium of the economy with horizon
`T` consists of the entries `t ≤ T`. -/
structure IsPath (P : ChoiceLaw ι) (u : ℝ → ℝ) (V0 Q0 : S → ι → ℝ) (F : Update ι X S)
    (z : ℕ → ((S → ι → ℝ) × (S → ι → ℝ)) × Plan ι X S) : Prop where
  terminal : (z 0).1 = (V0, Q0)
  auction : ∀ t s b, IsEquilibrium (R.stage (z t).1.1 (z t).1.2 s b) P u
    ((z t).2 s b).1 ((z t).2 s b).2
  update : ∀ t, (z (t + 1)).1 = F t (z t).1.1 (z t).1.2 (z t).2

/-- Stage economies have one small-risk-aversion threshold, whatever tomorrow's values are, as long
as the bond value stays in `[0, B]`. -/
theorem stage_threshold [Nonempty ι] {κ m B : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hB : 0 ≤ B)
    {U : ℝ → ℝ → ℝ} {C : Set ℝ} (hU : LinearLimit U m C)
    (hC : ∀ s b (p : ι → ℝ), (∀ j, 0 ≤ p j ∧ p j ≤ R.δ * B) → ∀ x j,
      (R.stage 0 0 s b).cons p x j ∈ C) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∀ V Q : S → ι → ℝ, (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ B) → ∀ s b,
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium (R.stage V Q s b) (logit κ) (U γ) e.1 e.2 := by
  have hδ : 0 < R.δ := R.δ_pos
  have key : ∀ a : S × ι, ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∀ V Q : S → ι → ℝ,
      (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ B) →
      ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium (R.stage V Q a.1 a.2) (logit κ) (U γ) e.1 e.2 := by
    rintro ⟨s, b⟩
    set E := R.stage 0 0 s b with hE
    have := E.nonempty_X
    obtain ⟨z, hz⟩ := Finite.exists_max fun z : X × X => |E.g z.1 - E.g z.2|
    set Γ := |E.g z.1 - E.g z.2| with hΓ
    set A := κ * (4 + κ * m * Γ / 2) * (R.δ * B) / 4
      * (E.size * Real.exp (κ * m * (R.δ * B) / 4 * E.size)) with hA
    have hA0 : 0 ≤ A := by
      have := E.size_nonneg; have := abs_nonneg (E.g z.1 - E.g z.2); positivity
    obtain ⟨ε, hε, h⟩ := hU (1 / (A + 1)) (by positivity)
    refine ⟨ε, hε, fun γ h0 h1 V Q hQ => ?_⟩
    refine Economy.existsUnique_explicit (E := R.stage V Q s b) (l := 0) (D := R.δ * B) hκ hm
      (by positivity) (h γ h0 h1) (fun x x' => hz (x, x')) (fun j => ?_) (fun p hp x j => ?_) ?_
    · have h1 : 0 ≤ (R.stage V Q s b).EQ j :=
        sum_nonneg fun s' _ => mul_nonneg (R.pr_nonneg s s') (hQ s' j).1
      have h2 : (R.stage V Q s b).EQ j ≤ B := by
        have : ∑ s', R.pr s s' * Q s' j ≤ ∑ s', R.pr s s' * B :=
          sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hQ s' j).2 (R.pr_nonneg s s')
        rw [← sum_mul, R.pr_sum, one_mul] at this
        exact this
      rw [zero_add]
      exact ⟨mul_nonneg hδ.le h1, mul_le_mul_of_nonneg_left h2 hδ.le⟩
    · refine hC s b p (fun k => ?_) x j
      have := hp k (Set.mem_univ k)
      rw [zero_add] at this
      exact this
    · have : κ * (1 / (A + 1)) * (4 + κ * m * Γ / 2) * (R.δ * B) / 4
          * (E.size * Real.exp (κ * m * (R.δ * B) / 4 * E.size)) = A / (A + 1) := by rw [hA]; ring
      refine lt_of_eq_of_lt this ?_
      rw [div_lt_one (by linarith)]; linarith
  choose ε hε h using key
  rcases isEmpty_or_nonempty (S × ι) with he | hne
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ s b => (he.false (s, b)).elim⟩
  obtain ⟨a, ha⟩ := Finite.exists_min ε
  exact ⟨ε a, hε a, fun γ g0 g1 V Q hQ s b => h (s, b) γ g0 (g1.trans_le (ha _)) V Q hQ⟩

/-- **One threshold for all horizons.** There is `ε > 0` such that for every `γ ∈ [0, ε)` there is
exactly one equilibrium path, for all numbers of remaining periods at once. Terminal values and the
rule that turns today's equilibrium into today's values may depend on `γ` in any way that keeps the
bond value in `[0, B]`. -/
theorem existsUnique_path [Nonempty ι] {κ m B : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hB : 0 ≤ B)
    {U : ℝ → ℝ → ℝ} {C : Set ℝ} (hU : LinearLimit U m C)
    (hC : ∀ s b (p : ι → ℝ), (∀ j, 0 ≤ p j ∧ p j ≤ R.δ * B) → ∀ x j,
      (R.stage 0 0 s b).cons p x j ∈ C)
    {V0 Q0 : ℝ → S → ι → ℝ} (hQ0 : ∀ γ s j, 0 ≤ Q0 γ s j ∧ Q0 γ s j ≤ B) {F : ℝ → Update ι X S}
    (hF : ∀ γ t V Q e, (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ B) →
      (∀ s b, IsEquilibrium (R.stage V Q s b) (logit κ) (U γ) (e s b).1 (e s b).2) →
      ∀ s j, 0 ≤ (F γ t V Q e).2 s j ∧ (F γ t V Q e).2 s j ≤ B) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε → ∃! z, R.IsPath (logit κ) (U γ) (V0 γ) (Q0 γ) (F γ) z := by
  classical
  obtain ⟨ε, hε, h⟩ := R.stage_threshold hκ hm hB hU hC
  refine ⟨ε, hε, fun γ g0 g1 => ?_⟩
  have hs := h γ g0 g1
  -- the equilibrium plan, given tomorrow's values
  have hplan : ∀ v : (S → ι → ℝ) × (S → ι → ℝ), (∀ s j, 0 ≤ v.2 s j ∧ v.2 s j ≤ B) →
      ∃ e : Plan ι X S, ∀ s b,
        IsEquilibrium (R.stage v.1 v.2 s b) (logit κ) (U γ) (e s b).1 (e s b).2 := fun v hv =>
    ⟨fun s b => (hs v.1 v.2 hv s b).choose, fun s b => (hs v.1 v.2 hv s b).choose_spec.1⟩
  set G : (S → ι → ℝ) × (S → ι → ℝ) → Plan ι X S := fun v =>
    if hv : ∀ s j, 0 ≤ v.2 s j ∧ v.2 s j ≤ B then (hplan v hv).choose else fun _ _ => (0, 0) with hG
  have hGs : ∀ v, (∀ s j, 0 ≤ v.2 s j ∧ v.2 s j ≤ B) → ∀ s b,
      IsEquilibrium (R.stage v.1 v.2 s b) (logit κ) (U γ) (G v s b).1 (G v s b).2 := fun v hv => by
    simp only [hG, dite_eq_left hv]; exact (hplan v hv).choose_spec
  set w : ℕ → (S → ι → ℝ) × (S → ι → ℝ) := fun t =>
    Nat.rec (V0 γ, Q0 γ) (fun t v => F γ t v.1 v.2 (G v)) t with hw
  have hw1 : ∀ t, w (t + 1) = F γ t (w t).1 (w t).2 (G (w t)) := fun t => rfl
  have hwB : ∀ t s j, 0 ≤ (w t).2 s j ∧ (w t).2 s j ≤ B := by
    intro t
    induction t with
    | zero => exact hQ0 γ
    | succ t ih => rw [hw1]; exact hF γ t _ _ _ ih (hGs _ ih)
  refine ⟨fun t => (w t, G (w t)), ⟨rfl, fun t s b => hGs _ (hwB t) s b, hw1⟩, fun z hz => ?_⟩
  have huniq : ∀ t, (z t).1 = w t → (z t).2 = G (w t) := fun t ht => by
    funext s b
    have h1 := hz.auction t s b
    rw [ht] at h1
    exact (hs _ _ (hwB t) s b).unique h1 (hGs _ (hwB t) s b)
  have hall : ∀ t, (z t).1 = w t := by
    intro t
    induction t with
    | zero => exact hz.terminal
    | succ t ih => rw [hz.update t, huniq t ih, ih, hw1]
  funext t
  exact Prod.ext (hall t) (huniq t (hall t))

/-! ### Eaton and Gersovitz default -/

/-- Value of repaying: the expected maximum over debt levels for logit shocks with scale `1 / κ`. -/
noncomputable def repayValue (κ : ℝ) (u : ℝ → ℝ) (V Q : S → ι → ℝ) (e : Plan ι X S) (s : S)
    (b : ι) : ℝ :=
  ∑ x, R.μ s x * (Real.log (∑ j, Real.exp (κ * (R.stage V Q s b).val u (e s b).1 x j)) / κ)

/-- The government defaults when the value `D t s` of default exceeds the value of repaying. A unit of
debt then pays nothing; otherwise it pays its coupon of one, and the part `1 - lam` that does not
mature is worth tomorrow's price (the recursion `Q = 1 + δ (1 - λ) Q'` of the paper). -/
noncomputable def defaultUpdate (κ : ℝ) (u : ℝ → ℝ) (D : ℕ → S → ℝ) : Update ι X S := fun t V Q e =>
  open Classical in
  (fun s b => max (R.repayValue κ u V Q e s b) (D t s),
   fun s b => if D t s ≤ R.repayValue κ u V Q e s b then
      1 + (1 - R.lam) * ∑ x, R.μ s x * ∑ j, (e s b).2 x j * (R.δ * (R.stage V Q s b).EQ j)
    else 0)

lemma defaultUpdate_mem {κ B : ℝ} {u : ℝ → ℝ} {D : ℕ → S → ℝ} (hl1 : R.lam ≤ 1)
    (hB : 1 + (1 - R.lam) * (R.δ * B) ≤ B) (hB0 : 0 ≤ B) (t : ℕ) (V Q : S → ι → ℝ)
    (e : Plan ι X S) (hQ : ∀ s j, 0 ≤ Q s j ∧ Q s j ≤ B)
    (he : ∀ s b, IsEquilibrium (R.stage V Q s b) (logit κ) u (e s b).1 (e s b).2) (s : S) (b : ι) :
    0 ≤ (R.defaultUpdate κ u D t V Q e).2 s b ∧ (R.defaultUpdate κ u D t V Q e).2 s b ≤ B := by
  classical
  have hEQ : ∀ j, 0 ≤ R.δ * (R.stage V Q s b).EQ j ∧ R.δ * (R.stage V Q s b).EQ j ≤ R.δ * B :=
    fun j => by
    have h1 : 0 ≤ (R.stage V Q s b).EQ j :=
      sum_nonneg fun s' _ => mul_nonneg (R.pr_nonneg s s') (hQ s' j).1
    have h2 : (R.stage V Q s b).EQ j ≤ B := by
      have : ∑ s', R.pr s s' * Q s' j ≤ ∑ s', R.pr s s' * B :=
        sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hQ s' j).2 (R.pr_nonneg s s')
      rw [← sum_mul, R.pr_sum, one_mul] at this
      exact this
    exact ⟨mul_nonneg R.δ_pos.le h1, mul_le_mul_of_nonneg_left h2 R.δ_pos.le⟩
  have hne : (univ : Finset ι).Nonempty := ⟨b, mem_univ _⟩
  have hπ : ∀ x j, 0 ≤ (e s b).2 x j := fun x j => by
    rw [(he s b).policy]; unfold logit; positivity
  have hπ1 : ∀ x, ∑ j, (e s b).2 x j = 1 := fun x => by
    simp only [(he s b).policy, logit]
    rw [← sum_div]
    exact div_self (sum_pos (fun _ _ => Real.exp_pos _) hne).ne'
  have hin : ∀ x, 0 ≤ ∑ j, (e s b).2 x j * (R.δ * (R.stage V Q s b).EQ j) ∧
      ∑ j, (e s b).2 x j * (R.δ * (R.stage V Q s b).EQ j) ≤ R.δ * B := fun x => by
    refine ⟨sum_nonneg fun j _ => mul_nonneg (hπ x j) (hEQ j).1, ?_⟩
    calc ∑ j, (e s b).2 x j * (R.δ * (R.stage V Q s b).EQ j)
        ≤ ∑ j, (e s b).2 x j * (R.δ * B) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hEQ j).2 (hπ x j)
      _ = R.δ * B := by rw [← sum_mul, hπ1, one_mul]
  have hP0 : 0 ≤ ∑ x, R.μ s x * ∑ j, (e s b).2 x j * (R.δ * (R.stage V Q s b).EQ j) :=
    sum_nonneg fun x _ => mul_nonneg (R.μ_pos s x).le (hin x).1
  have hP1 : ∑ x, R.μ s x * ∑ j, (e s b).2 x j * (R.δ * (R.stage V Q s b).EQ j) ≤ R.δ * B := by
    calc _ ≤ ∑ x, R.μ s x * (R.δ * B) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hin x).2 (R.μ_pos s x).le
      _ = R.δ * B := by rw [← sum_mul, R.μ_sum, one_mul]
  unfold defaultUpdate
  simp only
  split_ifs
  · constructor
    · have := mul_nonneg (sub_nonneg.2 hl1) hP0; linarith
    · have := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.2 hl1); linarith
  · exact ⟨le_rfl, hB0⟩

/-- **Finite-horizon Eaton and Gersovitz economy with CRRA utility.** Debt may have any maturity
`λ ≤ 1` with `δ (1 - λ) < 1`; default is chosen every period by comparing values; terminal values and
default values may depend on `γ` and on time. `B = 1 / (1 - δ (1 - λ))` is the value of a unit of
debt that is never defaulted on. If consumption is positive at all bids between zero and `δ B`, one
`ε > 0` gives exactly one equilibrium path for every `γ ∈ [0, ε)` and every horizon. -/
theorem eatonGersovitz_crra [Nonempty ι] {κ : ℝ} (hκ : 0 ≤ κ) (hl1 : R.lam ≤ 1)
    (hδl : R.δ * (1 - R.lam) < 1) {a b B : ℝ} (ha : 0 < a) (hB : B = 1 / (1 - R.δ * (1 - R.lam)))
    (hC : ∀ s i (p : ι → ℝ), (∀ j, 0 ≤ p j ∧ p j ≤ R.δ * B) → ∀ x j,
      (R.stage 0 0 s i).cons p x j ∈ Set.Icc a b)
    {V0 Q0 : ℝ → S → ι → ℝ} (hQ0 : ∀ γ s j, 0 ≤ Q0 γ s j ∧ Q0 γ s j ≤ B) (D : ℝ → ℕ → S → ℝ) :
    ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
      ∃! z, R.IsPath (logit κ) (crra γ) (V0 γ) (Q0 γ) (R.defaultUpdate κ (crra γ) (D γ)) z := by
  have h1 : 0 < 1 - R.δ * (1 - R.lam) := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBe : 1 + (1 - R.lam) * (R.δ * B) ≤ B := by
    have : B * (1 - R.δ * (1 - R.lam)) = 1 := by rw [hB]; field_simp
    linarith
  exact R.existsUnique_path hκ zero_le_one hB0 (crra_linearLimit (b := b) ha) hC hQ0
    fun γ t V Q e hQ he s j => R.defaultUpdate_mem hl1 hBe hB0 t V Q e hQ he s j

end Repeated

end OR02
