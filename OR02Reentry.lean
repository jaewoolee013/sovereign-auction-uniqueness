import OR02GumbelMean
import OR02Dynamic

/-!
# O-R02, the infinite-horizon model with re-entry

As in Section 3 of the paper, a government in default regains market access in each period with
probability `η`. Debt is written off completely in default (haircut one in the notation of the paper),
so re-entry is with no debt. The two equilibria of `OR02Dynamic` survive for every `η ∈ [0, 1]`.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

namespace Repeated

/-- Markov equilibrium when a government in default re-enters with probability `η` at debt level `z`.
All other conditions are those of `Markov`. -/
structure MarkovRe (R : Repeated ι X S) (h : S → ℝ) (η : ℝ) (z : ι) (M : Measure (ι → ℝ)) (u : ℝ → ℝ)
    (VR : S → ι → ℝ) (VD : S → ℝ) (d : S → ι → Bool) (Q : S → ι → ℝ) (q : S → ι → Quotes L)
    (o : S → ι → X → (ι → ℝ) → Outcome ι L) : Prop where
  auction : ∀ s b, SourceEquilibrium (R.stage (cont VR VD d) Q s b) M u (q s b) (o s b)
  repay : ∀ s b, VR s b = ∑ x, R.μ s x *
    ∫ ε, payoff (R.stage (cont VR VD d) Q s b) u (q s b) x ε (o s b x ε) ∂M
  /-- in default the government consumes its income net of spending and pays the cost; next period
  it is back in good standing with debt `z` with probability `η` -/
  exclusion : ∀ s, VD s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s
    + R.β * ∑ s', R.pr s s' * (η * cont VR VD d s' z + (1 - η) * VD s')
  decision : ∀ s b, (d s b = true → VD s ≤ VR s b) ∧ (d s b = false → VR s b ≤ VD s)
  lender : ∀ s b, Q s b = if d s b then 1 + (1 - R.lam) * ∑ x, R.μ s x *
    ∫ ε, R.δ * (R.stage (cont VR VD d) Q s b).EQ (o s b x ε).debt ∂M else 0

/-- Without re-entry this is the model with permanent exclusion. -/
lemma markovRe_zero {R : Repeated ι X S} {h : S → ℝ} {z : ι} {M : Measure (ι → ℝ)} {u : ℝ → ℝ}
    {VR : S → ι → ℝ} {VD : S → ℝ} {d : S → ι → Bool} {Q : S → ι → ℝ} {q : S → ι → Quotes L}
    {o : S → ι → X → (ι → ℝ) → Outcome ι L} :
    R.MarkovRe h 0 z M u VR VD d Q q o ↔ R.Markov h M u VR VD d Q q o := by
  constructor
  · rintro ⟨a, b, c, e, f⟩
    exact ⟨a, b, fun s => by have := c s; simpa using this, e, f⟩
  · rintro ⟨a, b, c, e, f⟩
    exact ⟨a, b, fun s => by have := c s; simpa using this, e, f⟩

end Repeated

/-! ### Values of default -/

/-- Value of default in state `s` when `U` is the utility of autarky and `k` the value of being in good
standing without debt. -/
noncomputable def reA (β η U : ℝ) (h : Fin 2 → ℝ) (k : ℝ) (s : Fin 2) : ℝ :=
  U - h s + β * (η * k + (1 - η) * ((U - (h 0 + h 1) / 2 + β * η * k) / (1 - β * (1 - η))))

section reA

variable {β η : ℝ}

lemma re_den (hβ : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 ≤ η) : 0 < 1 - β * (1 - η) := by nlinarith

lemma reA_eq (hd : 1 - β * (1 - η) ≠ 0) (U : ℝ) (h : Fin 2 → ℝ) (k : ℝ) (s : Fin 2) :
    reA β η U h k s = U - h s + β * (η * k + (1 - η) * ((reA β η U h k 0 + reA β η U h k 1) / 2)) := by
  unfold reA; field_simp; ring

lemma reA_sub (hd : 1 - β * (1 - η) ≠ 0) (U U' : ℝ) (h : Fin 2 → ℝ) (k k' : ℝ) (s : Fin 2) :
    reA β η U h k s - reA β η U' h k' s = (U - U' + β * η * (k - k')) / (1 - β * (1 - η)) := by
  unfold reA; field_simp; ring

lemma reA_close (hβ : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 ≤ η) {U U' k k' e : ℝ} (h : Fin 2 → ℝ)
    (hU : |U - U'| ≤ (1 - β) * e) (hk : |k - k'| ≤ e) (s : Fin 2) :
    |reA β η U h k s - reA β η U' h k' s| ≤ e := by
  have hd := re_den hβ hβ1 h0
  rw [reA_sub hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hk (mul_nonneg hβ h0)
  calc |U - U' + β * η * (k - k')| ≤ |U - U'| + |β * η * (k - k')| := abs_add_le _ _
    _ = |U - U'| + β * η * |k - k'| := by rw [abs_mul (β * η), abs_of_nonneg (mul_nonneg hβ h0)]
    _ ≤ (1 - β) * e + β * η * e := add_le_add hU h1
    _ = _ := by ring

end reA

section coarse

variable {β δ y b : ℝ} (hδ : 0 < δ) (hb : 0 < b)

/-- Values that solve the Bellman equations and support the default rule give an equilibrium. -/
lemma coarse_markovRe {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ} {h : Fin 2 → ℝ} {η : ℝ} {d : Fin 2 → Fin 2 → Bool}
    {r a : Fin 2 → ℝ} (hr : ∀ i, r i = bellman M β δ y b u d a r i) (hd0 : ∀ s, d s 0 = true)
    (ha : ∀ s, a s = u y - h s + β * (η * r 0 + (1 - η) * ((a 0 + a 1) / 2)))
    (hd : ∀ s i, (d s i = true → a s ≤ r i) ∧ (d s i = false → r i ≤ a s)) :
    ∃ (q : Fin 2 → Fin 2 → Quotes (Fin 2))
      (o : Fin 2 → Fin 2 → Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
      (coarse β δ y b hδ hb).MarkovRe h η 0 M u (fun _ => r) a d (bond d) q o ∧
      ∀ s i t c, 0 < t → t ≤ b → (q s i).bid.IsPriceAt t c →
        c = δ * ((bond d 0 1 + bond d 1 1) / 2) := by
  have H := fun s i => coarse_auction (β := β) (y := y) hδ hb
    (V := Repeated.cont (fun _ => r) a d) (Q := bond d) hties hpos u s i
  choose q o h1 h2 h3 using H
  refine ⟨q, o, ⟨h1, fun s i => ?_, fun s => ?_, hd, fun s i => ?_⟩, h2⟩
  · rw [hr i]; exact (h3 s i).symm
  · rw [ha s]
    show _ = ∑ _x : Unit, (1 : ℝ) * u (y - 0) - h s
      + β * ∑ s', (1 / 2 : ℝ) * (η * Repeated.cont (fun _ => r) a d s' 0 + (1 - η) * a s')
    have hc : ∀ s', Repeated.cont (fun _ => r) a d s' 0 = r 0 := fun s' => by
      unfold Repeated.cont; rw [hd0 s', ite_eq_left rfl]
    rw [Fin.sum_univ_two, univ_unique, sum_singleton, one_mul, sub_zero, hc, hc]; ring
  · show bond d s i = if d s i then 1 + (1 - (1 : ℝ)) * _ else 0
    unfold bond
    split_ifs
    · rw [sub_self, zero_mul, add_zero]
    · rfl

/-- The Bellman equation with the value of default that belongs to it has a solution. -/
lemma bellman_fixedRe {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hβ : 0 ≤ β) (hβ1 : β < 1) {η : ℝ} (h0 : 0 ≤ η)
    (u : ℝ → ℝ) (d : Fin 2 → Fin 2 → Bool) (h : Fin 2 → ℝ) :
    ∃ r : Fin 2 → ℝ, ∀ i, r i = bellman M β δ y b u d (reA β η (u y) h (r 0)) r i := by
  have hc : ContractingWith ⟨β, hβ⟩
      (fun r : Fin 2 → ℝ => bellman M β δ y b u d (reA β η (u y) h (r 0)) r) := by
    refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun r r' => ?_⟩
    refine (dist_pi_le_iff (mul_nonneg hβ dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq]
    have h1 : ∀ i, |r i - r' i| ≤ dist r r' := fun i => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist r r' i
    have := bellman_close (u := u) (u' := u) (a := reA β η (u y) h (r 0))
      (a' := reA β η (u y) h (r' 0)) (d := d) (δ := δ) (y := y) (b := b)
      (η := 0) hM hβ i (by simp) (by simp) h1
      (reA_close hβ hβ1 h0 h (by rw [sub_self, abs_zero]; exact mul_nonneg (by linarith) dist_nonneg) (h1 0))
    rw [zero_add] at this
    exact this
  exact ⟨hc.fixedPoint _, fun i => (congrFun hc.fixedPoint_isFixedPt i).symm⟩

/-- Solutions for nearby utility functions are close. -/
lemma bellman_stableRe {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hβ : 0 ≤ β) (hβ1 : β < 1) {η : ℝ} (h0 : 0 ≤ η)
    {u u' : ℝ → ℝ} {d : Fin 2 → Fin 2 → Bool} {h r r' : Fin 2 → ℝ} {e : ℝ}
    (hu0 : |u y - u' y| ≤ (1 - β) * e)
    (hu1 : ∀ i, |u (y - ![0, b] i) - u' (y - ![0, b] i)| ≤ (1 - β) * e)
    (hu2 : ∀ i, |u (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)
      - u' (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)| ≤ (1 - β) * e)
    (hr : ∀ i, r i = bellman M β δ y b u d (reA β η (u y) h (r 0)) r i)
    (hr' : ∀ i, r' i = bellman M β δ y b u' d (reA β η (u' y) h (r' 0)) r' i) (i : Fin 2) :
    |r i - r' i| ≤ e := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => |r i - r' i|
  by_contra hcon
  have h3 : e < |r j - r' j| := (not_le.1 hcon).trans_le (hj i)
  have h5 : (1 - β) * e ≤ (1 - β) * |r j - r' j| := mul_le_mul_of_nonneg_left h3.le (by linarith)
  have h4 := bellman_close (d := d) (δ := δ) (y := y) (b := b) hM hβ j (hu1 j) (hu2 j) hj
    (reA_close hβ hβ1 h0 h (hu0.trans h5) (hj 0))
  rw [← hr, ← hr'] at h4
  nlinarith

end coarse

/-- Parameters for which both default rules are supported with a margin `τ` when the government is
risk neutral. `k1`, `k2` are the values of repaying with no debt due in the two equilibria. -/
lemma coarse_designRe {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hpos : ∀ v j, 0 < choiceLaw M v j)
    {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ) (hδ1 : δ ≤ 1) (hβ1 : β < 1)
    {η ρ : ℝ} (hη0 : 0 ≤ η) (hρ1 : ρ < 1) :
    ∃ b k1 k2 a0 a1 τ : ℝ, 0 < b ∧ 0 < τ ∧
      k1 = b + β * k1 + emax M 0 ((δ - β) * b) ∧
      k2 = b + β * k2 + emax M 0 ((δ - β) * b / 2 - β / 2 * (k2 - a1)) ∧
      a1 + ρ * (k1 - k2) + τ ≤ k1 - b ∧ a0 + ρ * (k1 - k2) + τ ≤ k1 - b ∧ a0 + τ ≤ k2 - b ∧ a1 + τ ≤ k2 ∧ k2 - b + τ ≤ a1 ∧
      0 < b + β * (η * k2 + (1 - η) * ((a0 + a1) / 2)) - a0 ∧
      0 < b + β * (η * k2 + (1 - η) * ((a0 + a1) / 2)) - a1 := by
  set K := ∫ ε : Fin 2 → ℝ, (|ε 0| + |ε 1|) ∂M with hK
  have hK0 : 0 ≤ K := integral_nonneg fun ε => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = 16 * K / (1 - β) + 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbK : (1 - β) * b = 16 * K + (1 - β) := by rw [hb]; field_simp
  set x := (δ - β) * b with hx
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) hb0.le
  have hx1 : x ≤ (1 - β) * b := mul_le_mul_of_nonneg_right (by linarith) hb0.le
  have hβb : 0 < β * b := mul_pos hβ hb0
  obtain ⟨L, hL⟩ : ∃ L, L = (emax M 0 x - emax M 0 (x / 2 - β * b / 4)) / (1 - β) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    exact div_pos (sub_pos.2 (emax_strict hM hpos (by linarith))) h1β
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min ((1 - ρ) * L / 2) ((1 - β) * b / 8) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; exact lt_min (by have := mul_pos (sub_pos.2 hρ1) hL0; linarith) (by positivity)
  have hζ1 : ζ ≤ (1 - ρ) * L / 2 := by rw [hζ]; exact min_le_left _ _
  have hζ2 : ζ ≤ (1 - β) * b / 8 := by rw [hζ]; exact min_le_right _ _
  have hζ3 : ζ ≤ b / 8 := by nlinarith
  set t := x / 2 - β / 2 * (b - ζ) with ht
  obtain ⟨k1, hk1⟩ : ∃ k, k = (b + emax M 0 x) / (1 - β) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, k = (b + emax M 0 t) / (1 - β) := ⟨_, rfl⟩
  have e1 : (1 - β) * k1 = b + emax M 0 x := by rw [hk1]; field_simp
  have e2 : (1 - β) * k2 = b + emax M 0 t := by rw [hk2]; field_simp
  -- the value difference between the two equilibria
  have hgap : L ≤ k1 - k2 := by
    have h1 : t ≤ x / 2 - β * b / 4 := by rw [ht]; nlinarith
    have h2 := emax_mono hM (le_refl (0 : ℝ)) h1
    have h3 : (1 - β) * L = emax M 0 x - emax M 0 (x / 2 - β * b / 4) := by rw [hL]; field_simp
    have h4 : (1 - β) * L ≤ (1 - β) * (k1 - k2) := by rw [mul_sub, e1, e2, h3]; linarith
    exact le_of_mul_le_mul_left h4 h1β
  have hg : emax M 0 t ≤ (1 - β) * b / 2 + K := by
    refine (emax_le hM t).trans (add_le_add_left (max_le (by positivity) ?_) _)
    have : 0 ≤ β / 2 * (b - ζ) := mul_nonneg (by linarith) (by linarith)
    rw [ht]; linarith
  have hKb : K ≤ (1 - β) * b / 16 := by rw [hbK]; linarith
  have hgap' : (1 - ρ) * L ≤ (1 - ρ) * (k1 - k2) := mul_le_mul_of_nonneg_left hgap (by linarith)
  have hηb : 0 ≤ β * η * b := by positivity
  have e3 : β * (η * k2 + (1 - η) * ((k2 - b - ζ + (k2 - b + ζ)) / 2)) = β * k2 - β * b + β * η * b := by ring
  refine ⟨b, k1, k2, k2 - b - ζ, k2 - b + ζ, ζ, hb0, hζ0, by linarith, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_⟩
  · have : x / 2 - β / 2 * (k2 - (k2 - b + ζ)) = t := by rw [ht]; ring
    rw [this]; linarith
  · rw [e3]; linarith
  · rw [e3]; linarith

/-- **Two equilibria of the infinite-horizon model with re-entry.** Every period the government
borrows, one-period debt, default costs `h s > 0` and complete write-off, re-entry with any
probability `η ∈ [0, 1]`. Taste shocks with finite means that give every debt level positive
probability, `0 < β ≤ δ ≤ 1`, `β < 1`. There is one economy such that for every CRRA coefficient below
some `ε > 0`, zero included, there are two Markov equilibria with prices `δ` and `δ / 2` for new
debt. -/
theorem dynamic_multiplicity_reentry {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ) (hδ1 : δ ≤ 1)
    (hβ1 : β < 1) {η : ℝ} (hη0 : 0 ≤ η) (_hη1 : η ≤ 1) :
    ∃ (R : Repeated (Fin 2) Unit (Fin 2)) (h : Fin 2 → ℝ), R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      R.debt 0 = 0 ∧ 0 < R.debt 1 ∧ (∀ s, 0 < h s) ∧
      (∀ V Q s i (p : Fin 2 → ℝ) x j, (∀ k, 0 ≤ p k ∧ p k ≤ δ) →
        1 ≤ (R.stage V Q s i).cons p x j ∧ (R.stage V Q s i).cons p x j ≤ 1 + 2 * R.debt 1) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ∃ (VR VR' : Fin 2 → Fin 2 → ℝ) (VD VD' : Fin 2 → ℝ) (d d' : Fin 2 → Fin 2 → Bool)
          (Q Q' : Fin 2 → Fin 2 → ℝ) (q q' : Fin 2 → Fin 2 → Quotes (Fin 2))
          (o o' : Fin 2 → Fin 2 → Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
          R.MarkovRe h η 0 M (crra γ) VR VD d Q q o ∧ R.MarkovRe h η 0 M (crra γ) VR' VD' d' Q' q' o' ∧
          (∀ s i, d s i = true) ∧ (∀ s i, d' s i = false ↔ s = 1 ∧ i = 1) ∧
          ∀ s i t c c', 0 < t → t ≤ R.debt 1 → (q s i).bid.IsPriceAt t c →
            (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ / 2 := by
  obtain ⟨b, k1, k2, a0, a1, τ, hb, hτ, e1, e2, c1, c2, c3, c4, c5, h0, h1⟩ :=
    coarse_designRe hM hpos hβ hβδ hδ1 hβ1 hη0 (ρ := β * η / (1 - β * (1 - η))) (by
      rw [div_lt_one (re_den hβ.le hβ1 hη0)]; linarith)
  have hden := re_den hβ.le hβ1 hη0
  have hδ : 0 < δ := hβ.trans_le hβδ
  have h1β : 0 < 1 - β := by linarith
  set y := b + 1 with hy
  set h : Fin 2 → ℝ := ![b + β * (η * k2 + (1 - η) * ((a0 + a1) / 2)) - a0,
    b + β * (η * k2 + (1 - η) * ((a0 + a1) / 2)) - a1] with hh
  set d : Fin 2 → Fin 2 → Bool := fun _ _ => true with hd
  set d' : Fin 2 → Fin 2 → Bool := fun s i => !decide (s = 1 ∧ i = 1) with hd'
  set u0 : ℝ → ℝ := fun c => c - 1 with hu0
  have huy : u0 y = b := by simp only [hu0, hy]; ring
  -- values of default under risk neutrality
  have hA0 : reA β η (u0 y) h k2 0 = a0 := by
    rw [huy]; unfold reA; simp only [hh, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have hA1 : reA β η (u0 y) h k2 1 = a1 := by
    rw [huy]; unfold reA; simp only [hh, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have hB : ∀ s, reA β η (u0 y) h k1 s = reA β η (u0 y) h k2 s + β * η / (1 - β * (1 - η)) * (k1 - k2) :=
    fun s => by
      have := reA_sub hden.ne' (u0 y) (u0 y) h k1 k2 s
      rw [sub_self, zero_add] at this
      rw [eq_add_of_sub_eq this]; ring
  -- the two solutions under risk neutrality
  have hr1 : ∀ i, ![k1, k1 - b] i = bellman M β δ y b u0 d (reA β η (u0 y) h k1) ![k1, k1 - b] i := by
    have key : ∀ c, c + b + β * k1 + emax M 0 ((δ - β) * b)
        = emax M (c + b + β * k1) (c + b + δ * b + β * (k1 - b)) := fun c => by
      have := emax_shift hM 0 ((δ - β) * b) (c + b + β * k1)
      rw [zero_add, show (δ - β) * b + (c + b + β * k1) = c + b + δ * b + β * (k1 - b) by ring] at this
      rw [this]; ring
    intro i
    unfold bellman Repeated.cont bond
    simp only [hd, hu0, hy, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc k1 = 0 + b + β * k1 + emax M 0 ((δ - β) * b) := by linarith
        _ = _ := by rw [key]; congr 1 <;> ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc k1 - b = -b + b + β * k1 + emax M 0 ((δ - β) * b) := by linarith
        _ = _ := by rw [key]; congr 1 <;> ring
  have hr2 : ∀ i, ![k2, k2 - b] i = bellman M β δ y b u0 d' (reA β η (u0 y) h k2) ![k2, k2 - b] i := by
    have key : ∀ c, c + b + β * k2 + emax M 0 ((δ - β) * b / 2 - β / 2 * (k2 - a1))
        = emax M (c + b + β * k2) (c + b + δ / 2 * b + β * ((k2 - b + a1) / 2)) := fun c => by
      have := emax_shift hM 0 ((δ - β) * b / 2 - β / 2 * (k2 - a1)) (c + b + β * k2)
      rw [zero_add, show (δ - β) * b / 2 - β / 2 * (k2 - a1) + (c + b + β * k2)
        = c + b + δ / 2 * b + β * ((k2 - b + a1) / 2) by ring] at this
      rw [this]; ring
    have d00 : d' 0 0 = true := by simp [hd']
    have d10 : d' 1 0 = true := by simp [hd']
    have d01 : d' 0 1 = true := by simp [hd']
    have d11 : d' 1 1 = false := by simp [hd']
    intro i
    unfold bellman Repeated.cont bond
    rw [d00, d10, d01, d11, hA1]
    simp only [hu0, hy, ite_true, Bool.false_eq_true, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc k2 = 0 + b + β * k2 + emax M 0 ((δ - β) * b / 2 - β / 2 * (k2 - a1)) := by linarith
        _ = _ := by rw [key]; congr 1 <;> ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc k2 - b = -b + b + β * k2 + emax M 0 ((δ - β) * b / 2 - β / 2 * (k2 - a1)) := by linarith
        _ = _ := by rw [key]; congr 1 <;> ring
  have hi : ∀ i, 1 ≤ y - ![0, b] i ∧ y - ![0, b] i ≤ 1 + b := fun i => by
    fin_cases i
    · exact ⟨by show 1 ≤ y - 0; linarith, by show y - 0 ≤ 1 + b; linarith⟩
    · exact ⟨by show 1 ≤ y - b; linarith, by show y - b ≤ 1 + b; linarith⟩
  -- small risk aversion
  set e := τ / 2 with he
  have he0 : 0 < e := by positivity
  obtain ⟨ε, hε, hclose⟩ := crra_close (A := 1 + 2 * b) (by linarith) (η := (1 - β) * e) (by positivity)
  refine ⟨coarse β δ y b hδ hb, h, rfl, rfl, rfl, rfl, hb, fun s => ?_, fun V Q s i p x j hp => ?_,
    ε, hε, fun γ g0 g1 => ?_⟩
  · fin_cases s
    · exact h0
    · exact h1
  · have := coarse_cons (β := β) (y := y) hδ hb (V := V) (Q := Q) s i p x j
    rw [this]
    have p0 := mul_nonneg (hp 1).1 hb.le
    have p1 : p 1 * b ≤ b := by
      have := mul_le_mul_of_nonneg_right ((hp 1).2.trans hδ1) hb.le
      rwa [one_mul] at this
    show 1 ≤ _ ∧ _ ≤ 1 + 2 * b
    have hj : 0 ≤ ![0, p 1 * b] j ∧ ![0, p 1 * b] j ≤ b := by
      fin_cases j
      · exact ⟨le_rfl, hb.le⟩
      · exact ⟨p0, p1⟩
    constructor <;> linarith [(hi i).1, (hi i).2, hj.1, hj.2]
  · have hc := hclose γ g0 g1
    -- all consumption levels of the Bellman equations lie in `[1, 1 + 2 b]`
    have hu1 : ∀ i, |crra γ (y - ![0, b] i) - u0 (y - ![0, b] i)| ≤ (1 - β) * e := fun i =>
      hc _ ⟨(hi i).1, by linarith [(hi i).2]⟩
    have hu2 : ∀ (D : Fin 2 → Fin 2 → Bool) i,
        |crra γ (y - ![0, b] i + δ * ((bond D 0 1 + bond D 1 1) / 2) * b)
          - u0 (y - ![0, b] i + δ * ((bond D 0 1 + bond D 1 1) / 2) * b)| ≤ (1 - β) * e := by
      intro D i
      have hB : 0 ≤ (bond D 0 1 + bond D 1 1) / 2 ∧ (bond D 0 1 + bond D 1 1) / 2 ≤ 1 := by
        unfold bond; split_ifs <;> norm_num
      have m1 : 0 ≤ δ * ((bond D 0 1 + bond D 1 1) / 2) * b :=
        mul_nonneg (mul_nonneg hδ.le hB.1) hb.le
      have m2 : δ * ((bond D 0 1 + bond D 1 1) / 2) * b ≤ b := by
        have : δ * ((bond D 0 1 + bond D 1 1) / 2) ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right this hb.le
        rwa [one_mul] at this
      exact hc _ ⟨by linarith [(hi i).1], by linarith [(hi i).2]⟩
    have hyc : |crra γ y - u0 y| ≤ (1 - β) * e := hc y ⟨by linarith, by linarith⟩
    obtain ⟨r, hr⟩ := bellman_fixedRe (δ := δ) (y := y) (b := b) hM hβ.le hβ1 hη0 (crra γ) d h
    obtain ⟨r', hr'⟩ := bellman_fixedRe (δ := δ) (y := y) (b := b) hM hβ.le hβ1 hη0 (crra γ) d' h
    have s1 := bellman_stableRe hM hβ.le hβ1 hη0 hyc hu1 (hu2 d) hr hr1
    have s2 := bellman_stableRe hM hβ.le hβ1 hη0 hyc hu1 (hu2 d') hr' hr2
    have hAc := reA_close hβ.le hβ1 hη0 h hyc (s1 0)
    have hAc' := reA_close hβ.le hβ1 hη0 h hyc (s2 0)
    have a10 := abs_le.1 (s1 0)
    have a11 := abs_le.1 (s1 1)
    have a20 := abs_le.1 (s2 0)
    have a21 := abs_le.1 (s2 1)
    have A0 := abs_le.1 (hAc 0)
    have A1 := abs_le.1 (hAc 1)
    have B0 := abs_le.1 (hAc' 0)
    have B1 := abs_le.1 (hAc' 1)
    simp only [Matrix.cons_val_zero] at A0 A1 B0 B1
    rw [hB, hA0] at A0
    rw [hB, hA1] at A1
    rw [hA0] at B0
    rw [hA1] at B1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a10 a11 a20 a21
    have hτ' : τ = 2 * e := by rw [he]; ring
    obtain ⟨q, o, m1, m2⟩ := coarse_markovRe (β := β) (y := y) (h := h) hδ hb hties hpos hr
      (fun _ => rfl) (reA_eq hden.ne' _ _ _) (fun s i => ⟨fun _ => by
        fin_cases s <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          linarith [a10.1, a11.1, A0.2, A1.2], fun hf => by simp [hd] at hf⟩)
    obtain ⟨q', o', n1, n2⟩ := coarse_markovRe (β := β) (y := y) (h := h) hδ hb hties hpos hr'
      (fun s => by simp [hd']) (reA_eq hden.ne' _ _ _) (fun s i => by
        fin_cases s <;> fin_cases i <;> simp only [hd', Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp <;> linarith [a20.1, a21.1, a20.2, a21.2, B0.1, B1.1, B0.2, B1.2])
    refine ⟨_, _, _, _, d, d', _, _, q, q', o, o', m1, n1, fun _ _ => rfl, fun s i => ?_,
      fun s i t c c' ht1 ht2 hq hq' => ⟨?_, ?_⟩⟩
    · fin_cases s <;> fin_cases i <;> simp [hd']
    · rw [m2 s i t c ht1 ht2 hq]; simp [bond, hd]
    · rw [n2 s i t c' ht1 ht2 hq']; simp [bond, hd']; ring


/-- **Uniqueness for given continuation values, multiplicity with re-entry.** The statement of
`static_not_dynamic` for logit shocks and any re-entry probability `η ∈ [0, 1]`. -/
theorem static_not_dynamic_reentry {κ : ℝ} (hκ : 0 < κ) {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ)
    (hδ1 : δ ≤ 1) (hβ1 : β < 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ (R : Repeated (Fin 2) Unit (Fin 2)) (h : Fin 2 → ℝ), R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      R.debt 0 = 0 ∧ 0 < R.debt 1 ∧ (∀ s, 0 < h s) ∧ ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        (∀ V Q : Fin 2 → Fin 2 → ℝ, (∀ s j, 0 ≤ Q s j ∧ Q s j ≤ 1) → ∀ s b,
          ∃! e : (Fin 2 → ℝ) × (Unit → Fin 2 → ℝ),
            IsEquilibrium (R.stage V Q s b) (logit κ) (crra γ) e.1 e.2) ∧
        ∃ (VR VR' : Fin 2 → Fin 2 → ℝ) (VD VD' : Fin 2 → ℝ) (d d' : Fin 2 → Fin 2 → Bool)
          (Q Q' : Fin 2 → Fin 2 → ℝ) (q q' : Fin 2 → Fin 2 → Quotes (Fin 2))
          (o o' : Fin 2 → Fin 2 → Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
          R.MarkovRe h η 0 (Measure.pi fun _ => gumbel κ) (crra γ) VR VD d Q q o ∧
          R.MarkovRe h η 0 (Measure.pi fun _ => gumbel κ) (crra γ) VR' VD' d' Q' q' o' ∧
          (∀ s i, d s i = true) ∧ (∀ s i, d' s i = false ↔ s = 1 ∧ i = 1) ∧
          ∀ s i t c c', 0 < t → t ≤ R.debt 1 → (q s i).bid.IsPriceAt t c →
            (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ / 2 := by
  have hpos : ∀ v j, 0 < choiceLaw (Measure.pi fun _ : Fin 2 => gumbel κ) v j := fun v j => by
    rw [choiceLaw_gumbel hκ 1]; exact logit_pos _ _ _
  obtain ⟨R, h, h1, h2, h3, h4, h5, h6, h7, ε, hε, H⟩ := dynamic_multiplicity_reentry
    (fun j => integrable_coordinate (integrable_gumbel κ) j) (gumbel_noTies hκ) hpos hβ hβδ hδ1 hβ1
    hη0 hη1
  obtain ⟨ε', hε', H'⟩ := R.stage_threshold (B := 1) hκ.le zero_le_one zero_le_one
    (crra_linearLimit (a := 1) (b := 1 + 2 * R.debt 1) one_pos) fun s b p hp x j =>
      h7 0 0 s b p x j fun k => by have := hp k; rwa [h2, mul_one] at this
  exact ⟨R, h, h1, h2, h3, h4, h5, h6, min ε ε', lt_min hε hε', fun γ g0 g1 =>
    ⟨H' γ g0 (g1.trans_le (min_le_right _ _)), H γ g0 (g1.trans_le (min_le_left _ _))⟩⟩

end OR02
