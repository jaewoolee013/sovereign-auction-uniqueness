import OR02Grid

/-!
# O-R02, two equilibria on every finite grid

Fixed points of the joint map of values and bids, their form under risk neutrality, parameters that
support both default rules with a margin, and the theorem.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

attribute [local irreducible] TT

section fixed

variable {n : ℕ} {B gi : Fin (n + 2) → ℝ} {β y p κ K T R : ℝ} {M : Measure (Fin (n + 2) → ℝ)}
  {q : Fin (n + 2) → ℝ}

/-- Standing assumptions on the data of the joint map. -/
structure StepData (B gi : Fin (n + 2) → ℝ) (β y p κ K T R : ℝ) (M : Measure (Fin (n + 2) → ℝ))
    (q : Fin (n + 2) → ℝ) : Prop where
  prob : IsProbabilityMeasure M
  int : ∀ j, Integrable (fun ε : Fin (n + 2) → ℝ => ε j) M
  gi0 : ∀ k, 0 ≤ gi k
  sum : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j
  T0 : 0 < T
  range : ∀ j, 0 ≤ B j ∧ B j ≤ T
  y_eq : y = 1 + T
  β0 : 0 ≤ β
  β1 : β < 1
  p0 : 0 ≤ p
  p1 : p ≤ 1
  κ0 : 0 ≤ κ
  K_eq : K = 4 * T / (1 - β)
  q_range : ∀ i j, q i - q j ≤ R
  small : K * R * κ ≤ 2

/-- Utility functions with Lipschitz constant two on the relevant consumption levels. -/
def Lip2 (T : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Icc 1 (1 + 2 * T), ∀ c' ∈ Set.Icc 1 (1 + 2 * T), |u c - u c'| ≤ 2 * |c - c'|

variable (H : StepData B gi β y p κ K T R M q)

include H

lemma TT_contracting (d : Fin 2 → Fin (n + 2) → Bool) {u : ℝ → ℝ} (hu : Lip2 T u) (a : Fin 2 → ℝ) :
    ContractingWith ⟨(1 + β) / 2, by linarith [H.β0]⟩ (TT B gi β y p κ K d M q u a) := by
  have := H.prob
  have hlt : (1 + β) / 2 < 1 := by linarith [H.β1]
  refine ⟨by exact_mod_cast hlt,
    LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  have h := TT_close (d := d) (u := u) (u' := u) (a := a) (a' := a) H.int H.gi0 H.sum H.T0 H.range H.y_eq
    H.β0 H.β1 H.p0 H.p1 H.κ0 H.K_eq H.q_range H.small hu le_rfl (fun c _ => by simp) z z' le_rfl
    (fun s => by simp)
  rw [add_zero] at h
  exact h

/-- Fixed points for nearby data are close. -/
lemma TT_stable (d : Fin 2 → Fin (n + 2) → Bool) {u u' : ℝ → ℝ} (hu : Lip2 T u) {a a' : Fin 2 → ℝ}
    {e : ℝ} (he : 0 ≤ e) (hue : ∀ c ∈ Set.Icc 1 (1 + 2 * T), |u c - u' c| ≤ (1 - β) / 2 * e)
    (ha : ∀ s, |a s - a' s| ≤ e) {z z' : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)}
    (hz : TT B gi β y p κ K d M q u a z = z) (hz' : TT B gi β y p κ K d M q u' a' z' = z') :
    dist z z' ≤ e := by
  have := H.prob
  have hβ1 := H.β1
  by_contra hcon
  have h1 : e < dist z z' := not_le.1 hcon
  have h := TT_close (d := d) (u := u) (u' := u') (a := a) (a' := a') H.int H.gi0 H.sum H.T0 H.range
    H.y_eq H.β0 H.β1 H.p0 H.p1 H.κ0 H.K_eq H.q_range H.small hu
    (mul_nonneg (by linarith) he : (0 : ℝ) ≤ (1 - β) / 2 * e) hue z z' le_rfl fun s => (ha s).trans h1.le
  rw [hz, hz'] at h
  nlinarith

/-- With linear utility the solution has bids that do not depend on the debt due, and values that
fall one for one with it. -/
lemma TT_linear (d : Fin 2 → Fin (n + 2) → Bool) (a : Fin 2 → ℝ) (hB0 : B 0 = 0) :
    ∃ z, TT B gi β y p κ K d M q (fun c => c - 1) a z = z ∧
      ∀ i, z.1 i = z.1 0 - B i ∧ z.2 i = z.2 0 := by
  have := H.prob
  have hlin : Lip2 T fun c => c - 1 := fun c _ c' _ => by
    rw [show c - 1 - (c' - 1) = c - c' by ring]; linarith [abs_nonneg (c - c')]
  have hc := TT_contracting H d hlin a
  set S : Set ((Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)) :=
    {z | ∀ i, z.1 i = z.1 0 - B i ∧ z.2 i = z.2 0} with hS
  have hclosed : IsClosed S := by
    have c1 : ∀ i, Continuous fun z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ) => z.1 i :=
      fun i => (continuous_apply i).comp continuous_fst
    have c2 : ∀ i, Continuous fun z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ) => z.2 i :=
      fun i => (continuous_apply i).comp continuous_snd
    rw [hS, Set.ofPred_forall]
    exact isClosed_iInter fun i => (isClosed_eq (c1 i) ((c1 0).sub continuous_const)).inter
      (isClosed_eq (c2 i) (c2 0))
  have hmaps : ∀ z ∈ S, TT B gi β y p κ K d M q (fun c => c - 1) a z ∈ S := by
    intro z hz i
    have hf : ∀ j, fv B gi β y p d (fun c => c - 1) a z.1 (fun k => z.2 i k / K) i j
        = fv B gi β y p d (fun c => c - 1) a z.1 (fun k => z.2 0 k / K) 0 j + -B i := fun j => by
      unfold fv; rw [(hz i).2, hB0]; ring
    generalize hF : fv B gi β y p d (fun c => c - 1) a z.1 (fun k => z.2 0 k / K) 0 = F at hf
    have hf' : fv B gi β y p d (fun c => c - 1) a z.1 (fun k => z.2 i k / K) i = fun j => F j + -B i :=
      funext hf
    refine ⟨?_, funext fun k => ?_⟩
    · rw [TT_fst, TT_fst, hf', hF, emaxN_add H.int]; ring
    · rw [TT_snd, TT_snd, hf', hF]
      congr 1
      have he : ∀ j, Real.exp (κ * (F j + -B i)) = Real.exp (κ * -B i) * Real.exp (κ * F j) := fun j => by
        rw [← Real.exp_add]; congr 1; ring
      unfold avg
      simp only [he, mul_assoc, ← mul_sum]
      rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
  set z0 : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ) := (fun i => -B i, fun _ _ => 0) with hz0
  have h0 : z0 ∈ S := fun i => ⟨by simp [hz0, hB0], rfl⟩
  have hit : ∀ m : ℕ, (TT B gi β y p κ K d M q (fun c => c - 1) a)^[m] z0 ∈ S := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt,
    hclosed.mem_of_tendsto (hc.tendsto_iterate_fixedPoint z0) (Eventually.of_forall hit)⟩

end fixed

/-! ### The two default rules -/

/-- never default -/
def dnev (n : ℕ) : Fin 2 → Fin (n + 2) → Bool := fun _ _ => true

/-- default in state `1` at the largest debt level -/
def dtop (n : ℕ) : Fin 2 → Fin (n + 2) → Bool := fun s j => !decide (s = 1 ∧ j = Fin.last (n + 1))

section rules

variable {n : ℕ} {p : ℝ}

lemma dtop_last : dtop n 1 (Fin.last (n + 1)) = false := by simp [dtop]

lemma dtop_zero (j : Fin (n + 2)) : dtop n 0 j = true := by simp [dtop]

lemma dtop_one {j : Fin (n + 2)} (hj : j ≠ Fin.last (n + 1)) : dtop n 1 j = true := by simp [dtop, hj]

lemma bond_nev (j : Fin (n + 2)) : (1 - p) * gbond (dnev n) 0 j + p * gbond (dnev n) 1 j = 1 := by
  simp [gbond, dnev]

lemma bond_top (j : Fin (n + 2)) : (1 - p) * gbond (dtop n) 0 j + p * gbond (dtop n) 1 j
    = if j = Fin.last (n + 1) then 1 - p else 1 := by
  by_cases h : j = Fin.last (n + 1)
  · subst h; simp [gbond, dtop_zero, dtop_last]
  · simp [gbond, dtop_zero, dtop_one h, h]

end rules

lemma avg_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (w : α → ℝ) (hw : ∀ i ∈ s, 0 < w i) (c : ℝ) :
    avg s w (fun _ => c) = c := by
  unfold avg; rw [← sum_mul]; field_simp [(sum_pos hw hs).ne']

end OR02
