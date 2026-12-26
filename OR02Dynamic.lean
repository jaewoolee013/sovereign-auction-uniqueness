import OR02Character
import OR02Horizon

/-!
# O-R02, the infinite-horizon model of the paper: equilibria that differ through the future

The model of Section 3 of the paper with borrowing at every date, default followed by permanent
exclusion with a utility cost, and values `V`, `Q` that come out of the equilibrium itself. The
default decision is taken before the taste shocks of the auction are drawn.

With debt levels `0` and `b`, one-period debt and any taste shocks, including logit shocks, there
are economies with two Markov equilibria for all small risk aversion, among them risk neutrality.
For given `V`, `Q` the auction has one equilibrium here; the two equilibria have different `V`, `Q`.
So uniqueness for given continuation values does not carry over to the infinite-horizon model.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S L : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Fintype L]

namespace Repeated

/-- Continuation value before the default decision, given the decision `d`. -/
def cont (VR : S → ι → ℝ) (VD : S → ℝ) (d : S → ι → Bool) : S → ι → ℝ :=
  fun s b => if d s b then VR s b else VD s

/-- Markov equilibrium of the infinite-horizon model. `VR` and `VD` are the values of repaying and
of default, `h` the utility cost of default, `d` the default decision, `Q` the value of a unit of
debt, `q` the bid books and `o` the decisions at the auctions. -/
structure Markov (R : Repeated ι X S) (h : S → ℝ) (M : Measure (ι → ℝ)) (u : ℝ → ℝ)
    (VR : S → ι → ℝ) (VD : S → ℝ) (d : S → ι → Bool) (Q : S → ι → ℝ) (q : S → ι → Quotes L)
    (o : S → ι → X → (ι → ℝ) → Outcome ι L) : Prop where
  auction : ∀ s b, SourceEquilibrium (R.stage (cont VR VD d) Q s b) M u (q s b) (o s b)
  repay : ∀ s b, VR s b = ∑ x, R.μ s x *
    ∫ ε, payoff (R.stage (cont VR VD d) Q s b) u (q s b) x ε (o s b x ε) ∂M
  /-- after default the government consumes its income net of spending and pays the cost for ever -/
  exclusion : ∀ s, VD s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s + R.β * ∑ s', R.pr s s' * VD s'
  decision : ∀ s b, (d s b = true → VD s ≤ VR s b) ∧ (d s b = false → VR s b ≤ VD s)
  /-- coupon one plus the market value of what does not mature; nothing after default -/
  lender : ∀ s b, Q s b = if d s b then 1 + (1 - R.lam) * ∑ x, R.μ s x *
    ∫ ε, R.δ * (R.stage (cont VR VD d) Q s b).EQ (o s b x ε).debt ∂M else 0

end Repeated

/-! ### Expected maximum over two alternatives -/

section emax

variable {M : Measure (Fin 2 → ℝ)}

/-- expected value of the better of two alternatives -/
noncomputable def emax (M : Measure (Fin 2 → ℝ)) (a b : ℝ) : ℝ := ∫ ε, max (a + ε 0) (b + ε 1) ∂M

variable [IsProbabilityMeasure M] (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M)

include hM

lemma emax_integrable (a b : ℝ) : Integrable (fun ε : Fin 2 → ℝ => max (a + ε 0) (b + ε 1)) M :=
  ((integrable_const a).add (hM 0)).sup ((integrable_const b).add (hM 1))

lemma emax_shift (a b c : ℝ) : emax M (a + c) (b + c) = emax M a b + c := by
  have : ∀ ε : Fin 2 → ℝ, max (a + c + ε 0) (b + c + ε 1) = max (a + ε 0) (b + ε 1) + c := fun ε => by
    rw [← max_add_add_right]; congr 1 <;> ring
  unfold emax
  simp only [this]
  rw [integral_add (emax_integrable hM a b) (integrable_const _)]
  simp

lemma emax_mono {a b a' b' : ℝ} (h1 : a ≤ a') (h2 : b ≤ b') : emax M a b ≤ emax M a' b' :=
  integral_mono (emax_integrable hM a b) (emax_integrable hM a' b') fun ε =>
    max_le_max (by linarith) (by linarith)

lemma emax_close {a b a' b' e : ℝ} (h1 : |a - a'| ≤ e) (h2 : |b - b'| ≤ e) :
    |emax M a b - emax M a' b'| ≤ e := by
  have k1 := abs_le.1 h1
  have k2 := abs_le.1 h2
  have m1 := emax_mono hM (show a ≤ a' + e by linarith) (show b ≤ b' + e by linarith)
  have m2 := emax_mono hM (show a' ≤ a + e by linarith) (show b' ≤ b + e by linarith)
  rw [emax_shift hM] at m1 m2
  rw [abs_le]; constructor <;> linarith

/-- the second alternative is chosen with positive probability, so its value matters -/
lemma emax_strict (hpos : ∀ v j, 0 < choiceLaw M v j) {t t' : ℝ} (h : t' < t) :
    emax M 0 t' < emax M 0 t := by
  set A : Set (Fin 2 → ℝ) := {ε | ∀ i, ![0, t'] i + ε i ≤ ![0, t'] 1 + ε 1} with hA
  have hAm : MeasurableSet A := measurableSet_best _ _
  have hp : 0 < M.real A := hpos ![0, t'] 1
  have h1 : emax M 0 t' + (t - t') * M.real A ≤ emax M 0 t := by
    have e : (t - t') * M.real A = ∫ ε, A.indicator (fun _ => t - t') ε ∂M := by
      rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [e]
    unfold emax
    rw [← integral_add (emax_integrable hM _ _) ((integrable_const _).indicator hAm)]
    refine integral_mono ((emax_integrable hM _ _).add ((integrable_const _).indicator hAm))
      (emax_integrable hM _ _) fun ε => ?_
    simp only
    by_cases hε : ε ∈ A
    · rw [Set.indicator_of_mem hε]
      have := hε 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [max_eq_right (by linarith)]
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hε, add_zero]
      exact max_le_max le_rfl (by linarith)
  have := mul_pos (sub_pos.2 h) hp
  linarith

/-- crude upper bound -/
lemma emax_le (t : ℝ) : emax M 0 t ≤ max 0 t + ∫ ε, (|ε 0| + |ε 1|) ∂M := by
  have i1 : Integrable (fun ε : Fin 2 → ℝ => |ε 0| + |ε 1|) M := (hM 0).abs.add (hM 1).abs
  have : max 0 t + ∫ ε, (|ε 0| + |ε 1|) ∂M = ∫ ε : Fin 2 → ℝ, (max 0 t + (|ε 0| + |ε 1|)) ∂M := by
    rw [integral_add (integrable_const _) i1]; simp
  rw [this]
  refine integral_mono (emax_integrable hM _ _) ((integrable_const _).add i1) fun ε => ?_
  have h0 := le_abs_self (ε 0)
  have h1 := le_abs_self (ε 1)
  have h2 := abs_nonneg (ε 0)
  have h3 := abs_nonneg (ε 1)
  refine max_le ?_ ?_
  · linarith [le_max_left 0 t]
  · linarith [le_max_right 0 t]

end emax

/-! ### The economy -/

/-- Debt levels `0` and `b`, two equally likely states that differ only in the cost of default. -/
noncomputable def coarse (β δ y b : ℝ) (hδ : 0 < δ) (hb : 0 < b) :
    Repeated (Fin 2) Unit (Fin 2) where
  debt := ![0, b]
  debt_mono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i; simp [hb]
  lam := 1
  y := fun _ => y
  g := fun _ _ => 0
  μ := fun _ _ => 1
  μ_pos := fun _ _ => one_pos
  μ_sum := by simp
  β := β
  δ := δ
  δ_pos := hδ
  pr := fun _ _ => 1 / 2
  pr_nonneg := fun _ _ => by norm_num
  pr_sum := fun _ => by simp

/-- the auction of the example in state `s` with debt level `i` due -/
noncomputable abbrev coarseStage (β δ y b : ℝ) (hδ : 0 < δ) (hb : 0 < b) (V Q : Fin 2 → Fin 2 → ℝ)
    (s i : Fin 2) : Economy (Fin 2) Unit (Fin 2) := (coarse β δ y b hδ hb).stage V Q s i

section coarse

variable {β δ y b : ℝ} (hδ : 0 < δ) (hb : 0 < b) {V Q : Fin 2 → Fin 2 → ℝ}

local notation "𝓔" => coarseStage β δ y b hδ hb V Q

lemma coarse_resid (s i : Fin 2) : (𝓔 s i).resid = 0 := by
  show (1 - (1 : ℝ)) * _ = 0; ring

lemma coarse_issue (s i j : Fin 2) : (𝓔 s i).resid ≤ (𝓔 s i).debt j := by
  rw [coarse_resid]; show (0 : ℝ) ≤ ![0, b] j
  fin_cases j <;> simp [hb.le]

lemma coarse_accept0 (s i : Fin 2) : (𝓔 s i).accept 0 = {0, 1} := by
  unfold Economy.accept; rw [ite_eq_left (coarse_issue hδ hb s i 0)]; ext j; fin_cases j <;> simp

lemma coarse_accept1 (s i : Fin 2) : (𝓔 s i).accept 1 = {1} := by
  unfold Economy.accept; rw [ite_eq_left (coarse_issue hδ hb s i 1)]; ext j; fin_cases j <;> simp

lemma coarse_inc0 (s i : Fin 2) : (𝓔 s i).inc 0 = 0 := by
  unfold Economy.inc
  rw [ite_eq_left (coarse_issue hδ hb s i 0), coarse_resid]
  have : (univ.filter fun j : Fin 2 => j < 0) = ∅ := by ext j; simp
  rw [this, fold_empty]; show ![0, b] 0 - 0 = 0; simp

lemma coarse_inc1 (s i : Fin 2) : (𝓔 s i).inc 1 = b := by
  unfold Economy.inc
  rw [ite_eq_left (coarse_issue hδ hb s i 1), coarse_resid]
  have : (univ.filter fun j : Fin 2 => j < 1) = {0} := by ext j; fin_cases j <;> simp
  rw [this, fold_singleton]
  show ![0, b] 1 - max (![0, b] 0) 0 = b
  simp

lemma coarse_cons (s i : Fin 2) (p : Fin 2 → ℝ) (x : Unit) (j : Fin 2) :
    (𝓔 s i).cons p x j = y - ![0, b] i + ![0, p 1 * b] j := by
  have hr : (𝓔 s i).revenue p j = ![0, p 1 * b] j := by
    unfold Economy.revenue
    fin_cases j
    · have : (univ.filter fun k => (0 : Fin 2) ∈ (𝓔 s i).accept k) = {0} := by
        ext k; fin_cases k <;> simp [coarse_accept0, coarse_accept1]
      show ∑ k ∈ univ.filter (fun k => (0 : Fin 2) ∈ (𝓔 s i).accept k), _ = _
      rw [this, sum_singleton, coarse_inc0]; simp
    · have : (univ.filter fun k => (1 : Fin 2) ∈ (𝓔 s i).accept k) = {0, 1} := by
        ext k; fin_cases k <;> simp [coarse_accept0, coarse_accept1]
      show ∑ k ∈ univ.filter (fun k => (1 : Fin 2) ∈ (𝓔 s i).accept k), _ = _
      rw [this, sum_pair (by decide), coarse_inc0, coarse_inc1]; simp
  unfold Economy.cons
  rw [hr]
  show y - 0 - ![0, b] i + _ = _
  ring

lemma coarse_EV (s i j : Fin 2) : (𝓔 s i).EV j = (V 0 j + V 1 j) / 2 := by
  show ∑ s', (1 / 2 : ℝ) * V s' j = _
  rw [Fin.sum_univ_two]; ring

lemma coarse_EQ (s i j : Fin 2) : (𝓔 s i).EQ j = (Q 0 j + Q 1 j) / 2 := by
  show ∑ s', (1 / 2 : ℝ) * Q s' j = _
  rw [Fin.sum_univ_two]; ring

/-- **The auction for given `V`, `Q`.** With two debt levels the only traded price is the
unconditional expectation of `Q`, so an equilibrium exists for all shocks and its value is the
expected maximum of the two alternatives. -/
lemma coarse_auction {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) (u : ℝ → ℝ) (s i : Fin 2) :
    ∃ (q : Quotes (Fin 2)) (o : Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
      SourceEquilibrium (𝓔 s i) M u q o ∧
      (∀ t c, 0 < t → t ≤ b → q.bid.IsPriceAt t c → c = δ * ((Q 0 1 + Q 1 1) / 2)) ∧
      ∑ x, (𝓔 s i).μ x * ∫ ε, payoff (𝓔 s i) u q x ε (o x ε) ∂M
        = emax M (u (y - ![0, b] i) + β * ((V 0 0 + V 1 0) / 2))
          (u (y - ![0, b] i + δ * ((Q 0 1 + Q 1 1) / 2) * b) + β * ((V 0 1 + V 1 1) / 2)) := by
  set E := 𝓔 s i with hE
  set p1 := δ * ((Q 0 1 + Q 1 1) / 2) with hp1
  -- values of the two alternatives
  set v : Fin 2 → ℝ := ![u (y - ![0, b] i) + β * ((V 0 0 + V 1 0) / 2),
    u (y - ![0, b] i + p1 * b) + β * ((V 0 1 + V 1 1) / 2)] with hv
  set π := choiceLaw M v with hπ
  set p : Fin 2 → ℝ := ![(δ * (π 0 * E.EQ 0 + π 1 * E.EQ 1)) / (π 0 + π 1), p1] with hp
  have hval : ∀ x, E.val u p x = v := fun x => by
    funext j
    unfold Economy.val
    rw [hE, coarse_cons, coarse_EV]
    show u _ + β * _ = _
    fin_cases j <;> simp [hv, hp]
  have h0 := hpos v 0
  have h1 := hpos v 1
  have H : IsEquilibrium E (choiceLaw M) u p fun _ => π := by
    refine ⟨fun x j => by rw [hval], fun k => ?_⟩
    simp only [univ_unique, sum_singleton]
    show p k * (1 * ∑ j ∈ E.accept k, π j) = δ * (1 * ∑ j ∈ E.accept k, π j * E.EQ j)
    fin_cases k
    · show p 0 * (1 * ∑ j ∈ E.accept 0, π j) = δ * (1 * ∑ j ∈ E.accept 0, π j * E.EQ j)
      rw [hE, coarse_accept0, sum_pair (by decide), sum_pair (by decide), ← hE]
      have : 0 < π 0 + π 1 := add_pos h0 h1
      simp only [hp, Matrix.cons_val_zero]
      field_simp
    · show p 1 * (1 * ∑ j ∈ E.accept 1, π j) = δ * (1 * ∑ j ∈ E.accept 1, π j * E.EQ j)
      have e : p 1 = p1 := by simp [hp]
      rw [hE, coarse_accept1, sum_singleton, sum_singleton, coarse_EQ, e, hp1]
      ring
  have hord : PriceOrder E p := by
    intro k l hk hl _ _
    have : ∀ k, E.inc k ≠ 0 → k = 1 := fun k hk => by
      fin_cases k
      · exact absurd (coarse_inc0 hδ hb s i) hk
      · rfl
    rw [this k hk, this l hl]
  obtain ⟨q, o, h2, h3, -⟩ := grid_to_source hties H hord
  refine ⟨q, o, h2, fun t c ht1 ht2 hc => ?_, ?_⟩
  · have hu : units E 1 = b := by
      rw [units_issue E (coarse_issue hδ hb s i 1), hE, coarse_resid]
      show ![0, b] 1 - 0 = b; simp
    have := (h3 1 t (by rw [hu, hE, coarse_inc1, abs_of_pos hb]; linarith) (by rw [hu]; exact ht2)).1
      (coarse_issue hδ hb s i 1)
    rw [hc.unique this]; simp [hp]
  · simp only [univ_unique, sum_singleton]
    show 1 * ∫ ε, payoff E u q default ε (o default ε) ∂M = _
    rw [one_mul]
    unfold emax
    refine integral_congr_ae (Eventually.of_forall fun ε => ?_)
    have hpay : ∀ o', Feasible E q o' → payoff E u q default ε o' = v o'.debt + ε o'.debt :=
      fun o' ho' => by
        unfold payoff
        rw [cash_eq_revenue h3 ho', ← hval default]
        rfl
    have hopt := fun o' ho' => h2.optimal default ε o' ho'
    rw [hpay _ (h2.clears _ _)] at hopt
    simp only
    rw [hpay _ (h2.clears _ _)]
    have hle : ∀ j, v j + ε j ≤ v (o default ε).debt + ε (o default ε).debt := fun j => by
      obtain ⟨o', ho', rfl⟩ := exists_feasible h2.covers_bid h2.covers_ask j
      have := hopt o' ho'
      rwa [hpay _ ho'] at this
    refine le_antisymm ?_ (max_le (hle 0) (hle 1))
    generalize (o default ε).debt = j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- Bond value of the example when the default rule is `d`: debt matures after one period. -/
def bond (d : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → ℝ := fun s i => if d s i then 1 else 0

/-- The Bellman equation of repaying for a given default rule `d` and given values `a` of default. -/
noncomputable def bellman (M : Measure (Fin 2 → ℝ)) (β δ y b : ℝ) (u : ℝ → ℝ)
    (d : Fin 2 → Fin 2 → Bool) (a r : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  emax M (u (y - ![0, b] i) + β * ((Repeated.cont (fun _ => r) a d 0 0
      + Repeated.cont (fun _ => r) a d 1 0) / 2))
    (u (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)
      + β * ((Repeated.cont (fun _ => r) a d 0 1 + Repeated.cont (fun _ => r) a d 1 1) / 2))

/-- Values that solve the Bellman equations and support the default rule give an equilibrium. -/
lemma coarse_markov {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M] (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {u : ℝ → ℝ} {h : Fin 2 → ℝ} {d : Fin 2 → Fin 2 → Bool}
    {r a : Fin 2 → ℝ} (hr : ∀ i, r i = bellman M β δ y b u d a r i)
    (ha : ∀ s, a s = u y - h s + β * ((a 0 + a 1) / 2))
    (hd : ∀ s i, (d s i = true → a s ≤ r i) ∧ (d s i = false → r i ≤ a s)) :
    ∃ (q : Fin 2 → Fin 2 → Quotes (Fin 2))
      (o : Fin 2 → Fin 2 → Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
      (coarse β δ y b hδ hb).Markov h M u (fun _ => r) a d (bond d) q o ∧
      ∀ s i t c, 0 < t → t ≤ b → (q s i).bid.IsPriceAt t c →
        c = δ * ((bond d 0 1 + bond d 1 1) / 2) := by
  have H := fun s i => coarse_auction (β := β) (y := y) hδ hb
    (V := Repeated.cont (fun _ => r) a d) (Q := bond d) hties hpos u s i
  choose q o h1 h2 h3 using H
  refine ⟨q, o, ⟨h1, fun s i => ?_, fun s => ?_, hd, fun s i => ?_⟩, h2⟩
  · rw [hr i]; exact (h3 s i).symm
  · rw [ha s]
    show _ = ∑ _x : Unit, (1 : ℝ) * u (y - 0) - h s + β * ∑ s', (1 / 2 : ℝ) * a s'
    rw [Fin.sum_univ_two, univ_unique, sum_singleton, one_mul, sub_zero]; ring
  · show bond d s i = if d s i then 1 + (1 - (1 : ℝ)) * _ else 0
    unfold bond
    split_ifs
    · rw [sub_self, zero_mul, add_zero]
    · rfl

lemma cont_close {d : Fin 2 → Fin 2 → Bool} {a a' r r' : Fin 2 → ℝ} {e : ℝ}
    (h1 : ∀ i, |r i - r' i| ≤ e) (h2 : ∀ s, |a s - a' s| ≤ e) (s i : Fin 2) :
    |Repeated.cont (fun _ => r) a d s i - Repeated.cont (fun _ => r') a' d s i| ≤ e := by
  unfold Repeated.cont
  split_ifs
  · exact h1 i
  · exact h2 s

/-- The Bellman equation is a contraction, also with respect to the utility function. -/
lemma bellman_close {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hβ : 0 ≤ β) {u u' : ℝ → ℝ}
    {d : Fin 2 → Fin 2 → Bool} {a a' r r' : Fin 2 → ℝ} {η e : ℝ} (i : Fin 2)
    (hu1 : |u (y - ![0, b] i) - u' (y - ![0, b] i)| ≤ η)
    (hu2 : |u (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)
      - u' (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)| ≤ η)
    (h1 : ∀ i, |r i - r' i| ≤ e) (h2 : ∀ s, |a s - a' s| ≤ e) :
    |bellman M β δ y b u d a r i - bellman M β δ y b u' d a' r' i| ≤ η + β * e := by
  have key : ∀ (c c' : ℝ) (j : Fin 2), |c - c'| ≤ η →
      |c + β * ((Repeated.cont (fun _ => r) a d 0 j + Repeated.cont (fun _ => r) a d 1 j) / 2)
        - (c' + β * ((Repeated.cont (fun _ => r') a' d 0 j
          + Repeated.cont (fun _ => r') a' d 1 j) / 2))| ≤ η + β * e := by
    intro c c' j hc
    have k0 := abs_le.1 (cont_close (d := d) h1 h2 0 j)
    have k1 := abs_le.1 (cont_close (d := d) h1 h2 1 j)
    have k2 := abs_le.1 hc
    have m1 := mul_le_mul_of_nonneg_left (add_le_add k0.2 k1.2) hβ
    have m2 := mul_le_mul_of_nonneg_left (add_le_add k0.1 k1.1) hβ
    rw [abs_le]; constructor <;> linarith
  exact emax_close hM (key _ _ 0 hu1) (key _ _ 1 hu2)

lemma bellman_fixed {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hβ : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ)
    (d : Fin 2 → Fin 2 → Bool) (a : Fin 2 → ℝ) :
    ∃ r : Fin 2 → ℝ, ∀ i, r i = bellman M β δ y b u d a r i := by
  have hc : ContractingWith ⟨β, hβ⟩ (bellman M β δ y b u d a) := by
    refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun r r' => ?_⟩
    refine (dist_pi_le_iff (mul_nonneg hβ dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq]
    have h1 : ∀ i, |r i - r' i| ≤ dist r r' := fun i => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist r r' i
    have := bellman_close (u := u) (u' := u) (a := a) (a' := a) (d := d) (δ := δ) (y := y) (b := b)
      (η := 0) hM hβ i (by simp) (by simp) h1 (fun s => by simp)
    rw [zero_add] at this
    exact this
  exact ⟨hc.fixedPoint _, fun i => (congrFun hc.fixedPoint_isFixedPt i).symm⟩

/-- Solutions of the Bellman equations for nearby utility functions are close. -/
lemma bellman_stable {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hβ : 0 ≤ β) (hβ1 : β < 1) {u u' : ℝ → ℝ}
    {d : Fin 2 → Fin 2 → Bool} {a a' r r' : Fin 2 → ℝ} {η e : ℝ}
    (hu1 : ∀ i, |u (y - ![0, b] i) - u' (y - ![0, b] i)| ≤ η)
    (hu2 : ∀ i, |u (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)
      - u' (y - ![0, b] i + δ * ((bond d 0 1 + bond d 1 1) / 2) * b)| ≤ η)
    (h2 : ∀ s, |a s - a' s| ≤ e) (hηe : η + β * e ≤ e)
    (hr : ∀ i, r i = bellman M β δ y b u d a r i)
    (hr' : ∀ i, r' i = bellman M β δ y b u' d a' r' i) (i : Fin 2) : |r i - r' i| ≤ e := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => |r i - r' i|
  by_contra hcon
  have h3 : e < |r j - r' j| := (not_le.1 hcon).trans_le (hj i)
  have h4 := bellman_close (d := d) (δ := δ) (y := y) (b := b) hM hβ j (hu1 j) (hu2 j) hj
    fun s => (h2 s).trans h3.le
  rw [← hr, ← hr'] at h4
  nlinarith

end coarse

/-- Parameters for which both default rules are supported with a margin `τ` when the government is
risk neutral. `k1`, `k2` are the values of repaying with no debt due in the two equilibria. -/
lemma coarse_design {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hpos : ∀ v j, 0 < choiceLaw M v j)
    {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ) (hδ1 : δ ≤ 1) (hβ1 : β < 1) :
    ∃ b k1 k2 a0 a1 τ : ℝ, 0 < b ∧ 0 < τ ∧
      k1 = b + β * k1 + emax M 0 ((δ - β) * b) ∧
      k2 = b + β * k2 + emax M 0 ((δ - β) * b / 2 - β / 2 * (k2 - a1)) ∧
      a1 + τ ≤ k1 - b ∧ a0 + τ ≤ k1 - b ∧ a0 + τ ≤ k2 - b ∧ a1 + τ ≤ k2 ∧ k2 - b + τ ≤ a1 ∧
      0 < b + β * ((a0 + a1) / 2) - a0 ∧ 0 < b + β * ((a0 + a1) / 2) - a1 := by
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
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min (L / 2) ((1 - β) * b / 8) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; exact lt_min (by linarith) (by positivity)
  have hζ1 : ζ ≤ L / 2 := by rw [hζ]; exact min_le_left _ _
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
  refine ⟨b, k1, k2, k2 - b - ζ, k2 - b + ζ, ζ, hb0, hζ0, by linarith, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_⟩
  · have : x / 2 - β / 2 * (k2 - (k2 - b + ζ)) = t := by rw [ht]; ring
    rw [this]; linarith
  · nlinarith
  · nlinarith

lemma crra_one (γ : ℝ) : crra γ 1 = 0 := by unfold crra; split_ifs <;> simp

/-- CRRA utility is uniformly close to `c - 1` on `[1, A]` for small coefficients. -/
lemma crra_close {A : ℝ} (hA : 1 ≤ A) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
    ∀ c ∈ Set.Icc 1 A, |crra γ c - (c - 1)| ≤ η := by
  obtain ⟨ε, hε, h⟩ := crra_linearLimit (a := 1) (b := A) one_pos (η / A) (by positivity)
  refine ⟨ε, hε, fun γ h0 h1 c hc => ?_⟩
  have := h γ h0 h1 c hc 1 ⟨le_rfl, hA⟩
  unfold Economy.bend at this
  rw [crra_one, abs_of_nonneg (sub_nonneg.2 hc.1)] at this
  have e : crra γ c - (c - 1) = crra γ c - 1 * c - (0 - 1 * 1) := by ring
  rw [e]
  refine this.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hη.le

/-- **The infinite-horizon model has two equilibria for all small risk aversion.** Let the taste
shocks have finite means and give every debt level positive probability, for instance logit shocks,
and let `0 < β ≤ δ ≤ 1`, `β < 1`. There is one economy with borrowing at every date, one-period debt,
debt levels `0` and `b`, positive costs of default and positive consumption such that for every CRRA
coefficient below some `ε > 0`, zero included, there are two Markov equilibria. In the first the
government never defaults and new debt sells at `δ`; in the second it defaults on `b` in one of the
two states and new debt sells at `δ / 2`. -/
theorem dynamic_multiplicity {M : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin 2 → ℝ => ε j) M) (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ) (hδ1 : δ ≤ 1)
    (hβ1 : β < 1) :
    ∃ (R : Repeated (Fin 2) Unit (Fin 2)) (h : Fin 2 → ℝ), R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      R.debt 0 = 0 ∧ 0 < R.debt 1 ∧ (∀ s, 0 < h s) ∧
      (∀ V Q s i (p : Fin 2 → ℝ) x j, (∀ k, 0 ≤ p k ∧ p k ≤ δ) →
        1 ≤ (R.stage V Q s i).cons p x j ∧ (R.stage V Q s i).cons p x j ≤ 1 + 2 * R.debt 1) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ∃ (VR VR' : Fin 2 → Fin 2 → ℝ) (VD VD' : Fin 2 → ℝ) (d d' : Fin 2 → Fin 2 → Bool)
          (Q Q' : Fin 2 → Fin 2 → ℝ) (q q' : Fin 2 → Fin 2 → Quotes (Fin 2))
          (o o' : Fin 2 → Fin 2 → Unit → (Fin 2 → ℝ) → Outcome (Fin 2) (Fin 2)),
          R.Markov h M (crra γ) VR VD d Q q o ∧ R.Markov h M (crra γ) VR' VD' d' Q' q' o' ∧
          (∀ s i, d s i = true) ∧ (∀ s i, d' s i = false ↔ s = 1 ∧ i = 1) ∧
          ∀ s i t c c', 0 < t → t ≤ R.debt 1 → (q s i).bid.IsPriceAt t c →
            (q' s i).bid.IsPriceAt t c' → c = δ ∧ c' = δ / 2 := by
  obtain ⟨b, k1, k2, a0, a1, τ, hb, hτ, e1, e2, c1, c2, c3, c4, c5, h0, h1⟩ :=
    coarse_design hM hpos hβ hβδ hδ1 hβ1
  have hδ : 0 < δ := hβ.trans_le hβδ
  have h1β : 0 < 1 - β := by linarith
  set y := b + 1 with hy
  set h : Fin 2 → ℝ := ![b + β * ((a0 + a1) / 2) - a0, b + β * ((a0 + a1) / 2) - a1] with hh
  set d : Fin 2 → Fin 2 → Bool := fun _ _ => true with hd
  set d' : Fin 2 → Fin 2 → Bool := fun s i => !decide (s = 1 ∧ i = 1) with hd'
  -- values of default for the utility function `u`
  set A : (ℝ → ℝ) → Fin 2 → ℝ := fun u s =>
    u y - h s + β * ((u y - (h 0 + h 1) / 2) / (1 - β)) with hA
  have hAeq : ∀ u s, A u s = u y - h s + β * ((A u 0 + A u 1) / 2) := fun u s => by
    simp only [hA]; field_simp; ring
  set u0 : ℝ → ℝ := fun c => c - 1 with hu0
  have hA0 : A u0 0 = a0 := by
    simp only [hA, hu0, hh, hy, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have hA1 : A u0 1 = a1 := by
    simp only [hA, hu0, hh, hy, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  -- the two solutions under risk neutrality
  have hr1 : ∀ i, ![k1, k1 - b] i = bellman M β δ y b u0 d (A u0) ![k1, k1 - b] i := by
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
  have hr2 : ∀ i, ![k2, k2 - b] i = bellman M β δ y b u0 d' (A u0) ![k2, k2 - b] i := by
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
    have hAc : ∀ s, |A (crra γ) s - A u0 s| ≤ e := fun s => by
      have hyc : |crra γ y - u0 y| ≤ (1 - β) * e := hc y ⟨by linarith, by linarith⟩
      have : A (crra γ) s - A u0 s = (crra γ y - u0 y) / (1 - β) := by
        simp only [hA]; field_simp; ring
      rw [this, abs_div, abs_of_pos h1β, div_le_iff₀ h1β]; linarith
    have hηe : (1 - β) * e + β * e ≤ e := by linarith
    obtain ⟨r, hr⟩ := bellman_fixed (δ := δ) (y := y) (b := b) hM hβ.le hβ1 (crra γ) d (A (crra γ))
    obtain ⟨r', hr'⟩ := bellman_fixed (δ := δ) (y := y) (b := b) hM hβ.le hβ1 (crra γ) d' (A (crra γ))
    have s1 := bellman_stable hM hβ.le hβ1 hu1 (hu2 d) hAc hηe hr hr1
    have s2 := bellman_stable hM hβ.le hβ1 hu1 (hu2 d') hAc hηe hr' hr2
    have a10 := abs_le.1 (s1 0)
    have a11 := abs_le.1 (s1 1)
    have a20 := abs_le.1 (s2 0)
    have a21 := abs_le.1 (s2 1)
    have A0 := abs_le.1 (hAc 0)
    have A1 := abs_le.1 (hAc 1)
    rw [hA0] at A0
    rw [hA1] at A1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a10 a11 a20 a21
    have hτ' : τ = 2 * e := by rw [he]; ring
    obtain ⟨q, o, m1, m2⟩ := coarse_markov (β := β) (y := y) (h := h) hδ hb hties hpos hr
      (hAeq _) (fun s i => ⟨fun _ => by
        fin_cases s <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          linarith [a10.1, a11.1, A0.2, A1.2], fun hf => by simp [hd] at hf⟩)
    obtain ⟨q', o', n1, n2⟩ := coarse_markov (β := β) (y := y) (h := h) hδ hb hties hpos hr'
      (hAeq _) (fun s i => by
        fin_cases s <;> fin_cases i <;> simp only [hd', Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp <;> linarith [a20.1, a21.1, a20.2, a21.2, A0.1, A1.1, A0.2, A1.2])
    refine ⟨_, _, _, _, d, d', _, _, q, q', o, o', m1, n1, fun _ _ => rfl, fun s i => ?_,
      fun s i t c c' ht1 ht2 hq hq' => ⟨?_, ?_⟩⟩
    · fin_cases s <;> fin_cases i <;> simp [hd']
    · rw [m2 s i t c ht1 ht2 hq]; simp [bond, hd]
    · rw [n2 s i t c' ht1 ht2 hq']; simp [bond, hd']; ring

end OR02
