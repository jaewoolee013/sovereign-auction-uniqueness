import OR02GridMult

/-!
# O-R02, two equilibria on every finite grid: parameters

Risk-neutral solutions for both default rules and parameters that support them with a margin.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

attribute [local irreducible] TT

section revenue

variable {n : ℕ} {B gi P : Fin (n + 2) → ℝ} (h0 : ∀ k, 0 ≤ gi k)
  (hs : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j)

include h0 hs

lemma rv_le {c : ℝ} (hc : c ≤ 1) (hP : ∀ k, 0 ≤ P k ∧ P k ≤ c) (j : Fin (n + 2)) : rv gi P j ≤ c * B j := by
  unfold rv
  rw [← hs j, mul_sum]
  refine sum_le_sum fun k _ => ?_
  split_ifs
  · rw [min_eq_right ((hP k).2.trans hc), max_eq_right (hP k).1]
    exact mul_le_mul_of_nonneg_right (hP k).2 (h0 k)
  · simp

lemma rv_ge {c : ℝ} (hc : 0 ≤ c) (hP : ∀ k, c ≤ P k ∧ P k ≤ 1) (j : Fin (n + 2)) : c * B j ≤ rv gi P j := by
  unfold rv
  rw [← hs j, mul_sum]
  refine sum_le_sum fun k _ => ?_
  split_ifs
  · rw [min_eq_right (hP k).2, max_eq_right (hc.trans (hP k).1)]
    exact mul_le_mul_of_nonneg_right (hP k).1 (h0 k)
  · simp

lemma rv_last {c p : ℝ} (hc : c ≤ 1) (hP : ∀ k, 0 ≤ P k ∧ P k ≤ c)
    (hl : P (Fin.last (n + 1)) = c * (1 - p)) :
    rv gi P (Fin.last (n + 1)) ≤ c * B (Fin.last (n + 1)) - c * p * gi (Fin.last (n + 1)) := by
  have h1 : c * B (Fin.last (n + 1)) - rv gi P (Fin.last (n + 1)) = ∑ k, (c - P k) * gi k := by
    unfold rv
    rw [← hs, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (Fin.le_last k), ite_eq_left (Fin.le_last k),
      min_eq_right ((hP k).2.trans hc), max_eq_right (hP k).1]
    ring
  have h2 : (c - P (Fin.last (n + 1))) * gi (Fin.last (n + 1)) ≤ ∑ k, (c - P k) * gi k :=
    single_le_sum (f := fun k => (c - P k) * gi k)
      (fun k _ => mul_nonneg (sub_nonneg.2 (hP k).2) (h0 k)) (mem_univ _)
  rw [hl] at h2
  have h3 : (c - c * (1 - p)) * gi (Fin.last (n + 1)) = c * p * gi (Fin.last (n + 1)) := by ring
  linarith

end revenue

section congr

variable {n : ℕ} {B gi : Fin (n + 2) → ℝ} {β y p κ K : ℝ} {d : Fin 2 → Fin (n + 2) → Bool} {u : ℝ → ℝ}
  {a a' : Fin 2 → ℝ}

lemma fv_congr (h : ∀ s j, d s j = false → a s = a' s) (r P : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    fv B gi β y p d u a r P i = fv B gi β y p d u a' r P i := by
  have hc : ∀ s j, Repeated.cont (fun _ => r) a d s j = Repeated.cont (fun _ => r) a' d s j := fun s j => by
    unfold Repeated.cont
    split_ifs with hd
    · rfl
    · exact h s j (by simpa using hd)
  funext j; unfold fv; rw [hc, hc]

lemma TT_congr (h : ∀ s j, d s j = false → a s = a' s) (M : Measure (Fin (n + 2) → ℝ))
    (q : Fin (n + 2) → ℝ) (z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)) :
    TT B gi β y p κ K d M q u a z = TT B gi β y p κ K d M q u a' z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun k => ?_)
  · rw [TT_fst, TT_fst, fv_congr h]
  · rw [TT_snd, TT_snd, fv_congr h]

/-- Bids at a fixed point. -/
lemma TT_bid {M : Measure (Fin (n + 2) → ℝ)} {q : Fin (n + 2) → ℝ} (hK : 0 < K)
    {z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)}
    (hz : TT B gi β y p κ K d M q u a z = z) (i k : Fin (n + 2)) :
    z.2 i k / K = avg (univ.filter (k ≤ ·))
      (fun j => Real.exp (κ * fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i j)) q := by
  have h : z.2 i k = K * avg (univ.filter (k ≤ ·))
      (fun j => Real.exp (κ * fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i j)) q := by
    conv_lhs => rw [← hz]
    rw [TT_snd]
  rw [div_eq_iff hK.ne', mul_comm]; exact h

lemma TT_val {M : Measure (Fin (n + 2) → ℝ)} {q : Fin (n + 2) → ℝ}
    {z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)}
    (hz : TT B gi β y p κ K d M q u a z = z) (i : Fin (n + 2)) :
    z.1 i = emaxN M (fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i) := by
  conv_lhs => rw [← hz]
  rw [TT_fst]

end congr

/-- Parameters for both default rules under risk neutrality. -/
lemma grid_design {n : ℕ} {B gi : Fin (n + 2) → ℝ} {κ β δ T : ℝ} (hB0 : B 0 = 0) (h0 : ∀ k, 0 ≤ gi k)
    (hs : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j) (hT : T = B (Fin.last (n + 1))) (hT0 : 0 < T)
    (hr : ∀ j, 0 ≤ B j ∧ B j ≤ T) (hg : 0 < gi (Fin.last (n + 1)))
    (hprev : ∀ j, j ≠ Fin.last (n + 1) → B j ≤ T - gi (Fin.last (n + 1)))
    (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {M : Measure (Fin (n + 2) → ℝ)} [hM0 : IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin (n + 2) → ℝ => ε j) M) (hpos : ∀ v j, 0 < choiceLaw M v j) :
    ∃ (p K a0 a1 τ : ℝ) (z1 z2 : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)),
      0 < p ∧ p < 1 ∧ 0 < K ∧ 0 < τ ∧
      StepData B gi β (1 + T) p κ K T (δ * p) M (fun _ => δ) ∧
      StepData B gi β (1 + T) p κ K T (δ * p) M
        (fun j => δ * if j = Fin.last (n + 1) then 1 - p else 1) ∧
      (∀ a, TT B gi β (1 + T) p κ K (dnev n) M (fun _ => δ) (fun c => c - 1) a z1 = z1) ∧
      TT B gi β (1 + T) p κ K (dtop n) M (fun j => δ * if j = Fin.last (n + 1) then 1 - p else 1)
        (fun c => c - 1) ![a0, a1] z2 = z2 ∧
      (∀ i, a0 + τ ≤ z1.1 i ∧ a1 + τ ≤ z1.1 i ∧ a0 + τ ≤ z2.1 i ∧
        (i ≠ Fin.last (n + 1) → a1 + τ ≤ z2.1 i)) ∧
      z2.1 (Fin.last (n + 1)) + τ ≤ a1 ∧
      (emaxN M (fun j => (δ - β) * B j) < (1 - β) * T →
        0 < T + β * ((1 - p) * a0 + p * a1) - a0 ∧ 0 < T + β * ((1 - p) * a0 + p * a1) - a1) := by
  have h1β : 0 < 1 - β := by linarith
  set top := Fin.last (n + 1) with htop
  -- how much room there is
  set gap := (1 - β) * T - emaxN M (fun j => (δ - β) * B j) with hgap
  obtain ⟨ω, hω0, hω1, hω2⟩ : ∃ ω, 0 < ω ∧ ω ≤ gi top ∧ (0 < gap → ω ≤ gap) := by
    by_cases h : 0 < gap
    · exact ⟨min (gi top) gap, lt_min hg h, min_le_left _ _, fun _ => min_le_right _ _⟩
    · exact ⟨gi top, hg, le_rfl, fun h' => absurd h' h⟩
  set K := 4 * T / (1 - β) with hK
  have hK0 : 0 < K := by positivity
  -- the probability of the second state
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ : ∃ p, 0 < p ∧ p < 1 ∧ p * (T + ω) ≤ (1 - β) * ω / 4 ∧ K * (δ * p) * κ ≤ 2 := by
    refine ⟨min (1 / 2) (min ((1 - β) * ω / 4 / (T + ω)) (2 / (K * δ * κ))),
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
    · have := (min_le_right (1 / 2 : ℝ) (min ((1 - β) * ω / 4 / (T + ω)) (2 / (K * δ * κ)))).trans (min_le_left _ _)
      exact (le_div_iff₀ (by positivity)).1 this
    · have := (min_le_right (1 / 2 : ℝ) (min ((1 - β) * ω / 4 / (T + ω)) (2 / (K * δ * κ)))).trans (min_le_right _ _)
      have := (le_div_iff₀ (by positivity : 0 < K * δ * κ)).1 this
      linarith
  have hδp : 0 ≤ δ * p := by positivity
  have H1 : StepData B gi β (1 + T) p κ K T (δ * p) M (fun _ => δ) :=
    ⟨hM0, hM, h0, hs, hT0, hr, rfl, hβ.le, hβ1, hp0.le, hp1.le, hκ.le, hK, fun _ _ => by simpa using hδp, hp3⟩
  have H2 : StepData B gi β (1 + T) p κ K T (δ * p) M (fun j => δ * if j = top then 1 - p else 1) :=
    ⟨hM0, hM, h0, hs, hT0, hr, rfl, hβ.le, hβ1, hp0.le, hp1.le, hκ.le, hK, fun i j => by
      split_ifs <;> nlinarith, hp3⟩
  -- first solution
  obtain ⟨z1, hz1, hf1⟩ := TT_linear H1 (dnev n) 0 hB0
  have hz1' : ∀ a, TT B gi β (1 + T) p κ K (dnev n) M (fun _ => δ) (fun c => c - 1) a z1 = z1 := fun a => by
    rw [TT_congr (a' := 0) (fun s j h => by simp [dnev] at h)]; exact hz1
  set A1 := z1.1 0 with hA1
  have hP1 : ∀ k, z1.2 0 k / K = δ := fun k => by
    rw [TT_bid hK0 hz1 0 k]
    exact avg_const ⟨k, by simp⟩ _ (fun _ _ => Real.exp_pos _) δ
  set x1 : Fin (n + 2) → ℝ := fun j => T + δ * B j + β * (A1 - B j) with hx1
  have hrv1 : ∀ j, rv gi (fun k => z1.2 0 k / K) j = δ * B j := fun j => le_antisymm
    (rv_le h0 hs hδ1 (fun k => ⟨by rw [hP1]; exact hδ.le, (hP1 k).le⟩) j)
    (rv_ge h0 hs hδ.le (fun k => ⟨(hP1 k).ge, by rw [hP1]; exact hδ1⟩) j)
  have e1 : A1 = emaxN M x1 := by
    rw [hA1, TT_val hz1 0]
    congr 1
    funext j
    unfold fv Repeated.cont
    rw [hrv1, hB0]
    simp only [dnev, ite_true, hx1]
    rw [(hf1 j).1]; ring
  -- the loss
  set x1' : Fin (n + 2) → ℝ := fun j => x1 j - if j = top then δ * p * gi top else 0 with hx1'
  have hc0 : 0 < δ * p * gi top := by positivity
  set L := A1 - emaxN M x1' with hL
  have hL0 : 0 < L := by
    rw [hL, sub_pos, e1]
    refine emaxN_strict hM (fun j => ?_) (k := top) ?_ (hpos _ _)
    · simp only [hx1']; split_ifs <;> linarith
    · simp only [hx1', ite_true]; linarith
  set ζ := min L ω / 2 with hζ
  have hζ0 : 0 < ζ := by have := lt_min hL0 hω0; positivity
  have hζL : 2 * ζ ≤ L := by have := min_le_left L ω; rw [hζ]; linarith
  have hζω : 2 * ζ ≤ ω := by have := min_le_right L ω; rw [hζ]; linarith
  set a1 := A1 - T - ζ with ha1
  -- second solution
  obtain ⟨z2, hz2, hf2⟩ := TT_linear H2 (dtop n) ![0, a1] hB0
  set A2 := z2.1 0 with hA2
  have hP2 : ∀ k, δ * (1 - p) ≤ z2.2 0 k / K ∧ z2.2 0 k / K ≤ δ := fun k => by
    rw [TT_bid hK0 hz2 0 k]
    refine avg_mem ⟨k, by simp⟩ _ _ (fun _ _ => Real.exp_pos _) fun j _ => ?_
    split_ifs
    · exact ⟨le_rfl, by nlinarith⟩
    · exact ⟨by nlinarith, by linarith⟩
  have hP2t : z2.2 0 top / K = δ * (1 - p) := by
    rw [TT_bid hK0 hz2 0 top]
    have := avg_mem (s := univ.filter (top ≤ ·)) ⟨top, by simp⟩
      (fun j => Real.exp (κ * fv B gi β (1 + T) p (dtop n) (fun c => c - 1) ![0, a1] z2.1
        (fun k => z2.2 0 k / K) 0 j)) (fun j => δ * if j = top then 1 - p else 1)
      (fun _ _ => Real.exp_pos _) (l := δ * (1 - p)) (h := δ * (1 - p)) fun j hj => by
        have : j = top := le_antisymm (Fin.le_last j) (by simpa using hj)
        simp only [this, ite_true]; exact ⟨le_rfl, le_rfl⟩
    exact le_antisymm this.2 this.1
  have hq0 : 0 ≤ δ * (1 - p) := mul_nonneg hδ.le (by linarith)
  set v2 : Fin (n + 2) → ℝ := fun j => rv gi (fun k => z2.2 0 k / K) j with hv2
  have hv2a : ∀ j, v2 j ≤ δ * B j := fun j =>
    rv_le h0 hs hδ1 (fun k => ⟨hq0.trans (hP2 k).1, (hP2 k).2⟩) j
  have hv2b : ∀ j, δ * (1 - p) * B j ≤ v2 j := fun j =>
    rv_ge h0 hs hq0 (fun k => ⟨(hP2 k).1, (hP2 k).2.trans hδ1⟩) j
  have hv2t : v2 top ≤ δ * B top - δ * p * gi top :=
    rv_last h0 hs hδ1 (fun k => ⟨hq0.trans (hP2 k).1, (hP2 k).2⟩) hP2t
  set x2 : Fin (n + 2) → ℝ := fun j => T + v2 j
    + β * ((1 - p) * (A2 - B j) + p * if j = top then a1 else A2 - B j) with hx2
  have e2 : A2 = emaxN M x2 := by
    rw [hA2, TT_val hz2 0]
    congr 1
    funext j
    unfold fv Repeated.cont
    rw [dtop_zero, hB0]
    simp only [ite_true, hx2, hv2]
    rw [(hf2 j).1]
    by_cases hj : j = top
    · subst hj; rw [dtop_last]; simp; ring
    · rw [dtop_one hj]; simp [hj]; ring
  have hBt : B top = T := hT.symm
  -- comparison of the two solutions
  have hle : A2 ≤ A1 := by
    by_contra hcon
    have h1 : A1 < A2 := not_le.1 hcon
    have h2 := emaxN_mono hM (v := x2) (v' := fun j => x1 j + β * (A2 - A1)) fun j => by
      simp only [hx1, hx2]
      have := hv2a j
      split_ifs with hj
      · subst hj
        have : p * a1 ≤ p * (A2 - B top) := mul_le_mul_of_nonneg_left (by rw [hBt, ha1]; linarith) hp0.le
        have := mul_le_mul_of_nonneg_left this hβ.le
        linarith
      · linarith
    rw [emaxN_add hM, ← e1, ← e2] at h2
    nlinarith
  have hlow : A2 ≤ A1 - L := by
    have h2 := emaxN_mono hM (v := x2) (v' := x1') fun j => by
      simp only [hx1', hx1, hx2]
      have h3 := mul_le_mul_of_nonneg_left hle hβ.le
      split_ifs with hj
      · subst hj
        have h4 : (1 - p) * (A2 - B top) + p * a1 ≤ A1 - B top := by
          rw [ha1, hBt]; nlinarith
        have := mul_le_mul_of_nonneg_left h4 hβ.le
        linarith
      · have := hv2a j; linarith
    rw [← e2] at h2; rw [hL]; linarith
  have hup : A1 - A2 ≤ ω / 4 := by
    have h2 := emaxN_mono hM (v := x1) (v' := fun j => x2 j + (δ * p * T + β * (A1 - A2) + β * (p * ζ))) fun j => by
      simp only [hx1, hx2]
      have h3 := hv2b j
      have h4 : δ * p * B j ≤ δ * p * T := mul_le_mul_of_nonneg_left (hr j).2 hδp
      have h5 : 0 ≤ β * (p * ζ) := by positivity
      split_ifs with hj
      · subst hj
        have h6 : A1 - B top ≤ (1 - p) * (A2 - B top) + p * a1 + (A1 - A2) + p * ζ := by
          rw [ha1, hBt]; nlinarith
        have := mul_le_mul_of_nonneg_left h6 hβ.le
        linarith
      · linarith
    rw [emaxN_add hM, ← e1, ← e2] at h2
    have h3 : δ * p * T + β * (p * ζ) ≤ p * (T + ω) := by
      have h6 : δ * (p * T) ≤ 1 * (p * T) := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      have h7 : β * (p * ζ) ≤ 1 * (p * ζ) := mul_le_mul_of_nonneg_right hβ1.le (by positivity)
      have h8 : p * ζ ≤ p * ω := mul_le_mul_of_nonneg_left (by linarith) hp0.le
      linarith
    have h4 : (1 - β) * (A1 - A2) ≤ (1 - β) * (ω / 4) := by linarith
    exact le_of_mul_le_mul_left h4 h1β
  refine ⟨p, K, A2 - T - ζ, a1, ζ, z1, z2, hp0, hp1, hK0, hζ0, H1, H2, hz1', ?_, fun i => ?_, ?_, fun hgp => ?_⟩
  · rw [TT_congr (a' := ![0, a1]) (fun s j h => ?_)]
    · exact hz2
    · fin_cases s
      · simp [dtop] at h
      · rfl
  · have hi := (hr i).2
    refine ⟨?_, ?_, ?_, fun hne => ?_⟩
    · rw [(hf1 i).1]; linarith
    · rw [(hf1 i).1, ha1]; linarith
    · rw [(hf2 i).1]; linarith
    · have := hprev i hne
      rw [(hf2 i).1, ha1]; linarith
  · rw [(hf2 top).1, hBt, ha1]; linarith
  · have hg0 : 0 < gap := sub_pos.2 hgp
    have hω3 := hω2 hg0
    -- the value of good standing in closed form
    have e3 : A1 = emaxN M (fun j => (δ - β) * B j) + (T + β * A1) := by
      conv_lhs => rw [e1]
      rw [← emaxN_add hM]
      congr 1
      funext j; simp only [hx1]; ring
    have h5 : (1 - β) * A1 = T + ((1 - β) * T - gap) := by rw [hgap]; linarith
    have h6 : β * ((1 - p) * (a1 - (A2 - T - ζ))) ≤ ω / 4 := by
      have h7 : a1 - (A2 - T - ζ) = A1 - A2 := by rw [ha1]; ring
      rw [h7]
      have h8 : (1 - p) * (A1 - A2) ≤ 1 * (A1 - A2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h9 : 0 ≤ (1 - p) * (A1 - A2) := mul_nonneg (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right hβ1.le h9
      linarith
    have h10 : 0 < (1 - β) * ζ := by positivity
    have h11 : 0 < T + β * ((1 - p) * (A2 - T - ζ) + p * a1) - a1 := by
      have : T + β * ((1 - p) * (A2 - T - ζ) + p * a1) - a1
          = T - (1 - β) * a1 - β * ((1 - p) * (a1 - (A2 - T - ζ))) := by ring
      rw [this]
      have : (1 - β) * a1 = (1 - β) * A1 - (1 - β) * T - (1 - β) * ζ := by rw [ha1]; ring
      rw [this, h5]; linarith
    refine ⟨?_, h11⟩
    have : A2 - T - ζ ≤ a1 := by rw [ha1]; linarith
    linarith

end OR02
