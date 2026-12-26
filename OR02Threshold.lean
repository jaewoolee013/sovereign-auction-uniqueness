import OR02Ladder
import OR01Sharp

/-!
# O-R02, the order of the curvature threshold: economies

The scalar equation of `OR02Ladder` as an economy with `n + 2` debt levels, unit increments and
logit choice, and the two-sided statement on the order of the curvature threshold.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01 OR01.Economy

lemma ladW_eq (κ : ℝ) (V : ℕ → ℝ) (z : ℝ) (i : ℕ) :
    ladW κ V z i = Real.exp (κ * (Real.log (lad κ V z i).1 + V i)) := rfl

lemma ladP_eq (κ : ℝ) (V : ℕ → ℝ) (z : ℝ) (i : ℕ) :
    ladP κ V z i = 1 - ladW κ V z 0 / (2 * (lad κ V z (i + 1)).2) := rfl

lemma lad_zero (κ : ℝ) (V : ℕ → ℝ) (z : ℝ) : lad κ V z 0 = (z, 0) := rfl

attribute [local irreducible] lad ladW ladP

lemma sum_fin_le {N : ℕ} (F : ℕ → ℝ) (j : Fin N) :
    ∑ k : Fin N, (if k ≤ j then F k else 0) = ∑ k ∈ range ((j : ℕ) + 1), F k := by
  have h := Fin.sum_univ_eq_sum_range (fun k => if k ≤ (j : ℕ) then F k else 0) N
  simp only [Fin.val_fin_le] at h
  rw [h, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k; simp only [mem_filter, mem_range]; have := j.isLt; omega

/-- Sum over the levels from `k` up, counted from the top. -/
lemma sum_fin_ge {N : ℕ} (F : ℕ → ℝ) (k : Fin N) :
    ∑ j : Fin N, (if k ≤ j then F (N - 1 - j) else 0) = ∑ l ∈ range (N - k), F l := by
  have h := Fin.sum_univ_eq_sum_range (fun j => if (k : ℕ) ≤ j then F (N - 1 - j) else 0) N
  simp only [Fin.val_fin_le] at h
  rw [h, ← sum_range_reflect, ← sum_filter_add_sum_filter_not (range N) (fun l => l < N - k)]
  have h1 : ∑ l ∈ (range N).filter (fun l => ¬ l < N - k),
      (if (k : ℕ) ≤ N - 1 - l then F (N - 1 - (N - 1 - l)) else 0) = 0 := by
    refine sum_eq_zero fun l hl => ite_eq_right ?_
    simp only [mem_filter, mem_range] at hl
    have := k.isLt; omega
  rw [h1, add_zero]
  refine sum_congr ?_ fun l hl => ?_
  · ext l; simp only [mem_filter, mem_range]; omega
  · simp only [mem_range] at hl
    rw [ite_eq_left (by have := k.isLt; omega)]; congr 1; omega

/-- `N` debt levels `1, …, N`, no private information, bond values `1, …, 1, 1/2` after
discounting, discounted continuation values `W` counted from the top. -/
noncomputable def ladEco (N : ℕ) (β δ Y : ℝ) (W : ℕ → ℝ) (hδ : 0 < δ) : Economy (Fin N) Unit Unit where
  debt := fun j => (j : ℕ) + 1
  debt_mono := fun a b h => by
    have : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast h
    simp only; linarith
  b0 := 0
  lam := 1
  y := Y
  g := fun _ => 0
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_sum := by simp
  β := β
  δ := δ
  δ_pos := hδ
  prS := fun _ => 1
  prS_nonneg := fun _ => zero_le_one
  prS_sum := by simp
  V := fun _ j => W (N - 1 - j) / β
  Q := fun _ j => (if N - 1 - (j : ℕ) = 0 then 1 / 2 else 1) / δ

section

variable {N : ℕ} {β δ Y : ℝ} {W : ℕ → ℝ} (hδ : 0 < δ)

lemma lad_resid : (ladEco N β δ Y W hδ).resid = 0 := by show (1 - (1 : ℝ)) * 0 = 0; ring

lemma lad_issue (j : Fin N) : (ladEco N β δ Y W hδ).resid ≤ (ladEco N β δ Y W hδ).debt j := by
  rw [lad_resid]; show (0 : ℝ) ≤ (j : ℕ) + 1; positivity

lemma lad_accept (k : Fin N) : (ladEco N β δ Y W hδ).accept k = univ.filter (k ≤ ·) :=
  accept_issue _ (lad_issue hδ k)

lemma lad_inc (k : Fin N) : (ladEco N β δ Y W hδ).inc k = 1 := by
  set E := ladEco N β δ Y W hδ with hE
  set f : ℕ → ℝ := fun k => if h : k < N then E.inc ⟨k, h⟩ else 0 with hf
  have hfk : ∀ k : Fin N, f k = E.inc k := fun k => by simp [hf, k.isLt]
  have q : ∀ j : Fin N, ∑ k ∈ range ((j : ℕ) + 1), f k = (j : ℕ) + 1 := fun j => by
    have h := E.market_clears j
    unfold Economy.quantity at h
    rw [sum_filter] at h
    rw [← sum_fin_le]
    simp only [hfk]
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (h.trans ?_)
    · rw [hE, lad_accept]; simp
    · show ((j : ℕ) : ℝ) + 1 - (1 - 1) * 0 = _; ring
  rw [← hfk]
  rcases hk : (k : ℕ) with _ | i
  · have := q k; rw [hk] at this; simpa using this
  · have h1 := q k
    have h2 := q ⟨i, by have := k.isLt; omega⟩
    rw [hk, sum_range_succ] at h1
    simp only at h2
    rw [h2] at h1; push_cast at h1; linarith

lemma lad_size : (ladEco N β δ Y W hδ).size = N := by
  unfold Economy.size
  rw [sum_congr rfl fun k _ => by rw [lad_inc hδ k, abs_one], sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

lemma lad_revenue {p : Fin N → ℝ} (P : ℕ → ℝ) (hp : ∀ k : Fin N, p k = P k) (j : Fin N) :
    (ladEco N β δ Y W hδ).revenue p j = ∑ k ∈ range ((j : ℕ) + 1), P k := by
  unfold Economy.revenue
  rw [sum_filter, ← sum_fin_le P j]
  refine sum_congr rfl fun k _ => ?_
  rw [lad_accept hδ k, lad_inc hδ k, mul_one, hp]
  simp only [mem_filter, mem_univ, true_and]

lemma lad_EQ (j : Fin N) :
    δ * (ladEco N β δ Y W hδ).EQ j = if N - 1 - (j : ℕ) = 0 then 1 / 2 else 1 := by
  simp only [Economy.EQ, ladEco, univ_unique, sum_singleton, one_mul]
  exact mul_div_cancel₀ _ hδ.ne'

lemma lad_cons_eq (p : Fin N → ℝ) (x : Unit) (j : Fin N) :
    (ladEco N β δ Y W hδ).cons p x j = Y + (ladEco N β δ Y W hδ).revenue p j := by
  show Y - 0 - 0 + _ = _; ring

/-- Consumption at the levels of the economy is the ladder. -/
lemma lad_cons {κ : ℝ} {V : ℕ → ℝ} {z : ℝ} (hz : (lad κ V z N).1 = Y) (j : Fin N) :
    (ladEco N β δ Y W hδ).cons (fun k => ladP κ V z (N - 1 - k)) () j = (lad κ V z (N - 1 - j)).1 := by
  have h1 := lad_cons_eq (β := β) (Y := Y) (W := W) hδ (fun k => ladP κ V z (N - 1 - k)) () j
  have hj := j.isLt
  have h2 := lad_sum κ V z (N - 1 - j) ((j : ℕ) + 1)
  rw [show N - 1 - (j : ℕ) + ((j : ℕ) + 1) = N by omega, hz] at h2
  rw [h1, h2, lad_revenue hδ (fun k => ladP κ V z (N - 1 - k)) fun _ => rfl]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.1 hl
  congr 1; omega

/-- Solutions of the scalar equation are equilibria. -/
lemma lad_equilibrium (hβ : β ≠ 0) {κ z : ℝ} (hz : (lad κ W z N).1 = Y) :
    ∃ π, IsEquilibrium (ladEco N β δ Y W hδ) (logit κ) Real.log
      (fun k => ladP κ W z (N - 1 - k)) π := by
  set E := ladEco N β δ Y W hδ with hE
  set p : Fin N → ℝ := fun k => ladP κ W z (N - 1 - k) with hp
  set w := ladW κ W z with hw
  have hval : ∀ j : Fin N, Real.exp (κ * E.val Real.log p () j) = w (N - 1 - j) := fun j => by
    have h1 : E.β * E.EV j = W (N - 1 - j) := by
      simp only [hE, Economy.EV, ladEco, univ_unique, sum_singleton, one_mul]
      exact mul_div_cancel₀ _ hβ
    unfold Economy.val
    rw [h1, hE, lad_cons hδ hz j, hw, ladW_eq]
  refine ⟨fun _ j => logit κ (E.val Real.log p ()) j, fun _ _ => rfl, fun k => ?_⟩
  have hμ : ∀ F : Unit → ℝ, ∑ x, E.μ x * F x = F () := fun F => by simp [hE, ladEco]
  rw [hμ, hμ]
  have hacc : E.accept k = univ.filter (k ≤ ·) := lad_accept hδ k
  have hδE : E.δ = δ := rfl
  set Z := ∑ i, Real.exp (κ * E.val Real.log p () i) with hZ
  have hπ : ∀ j, logit κ (E.val Real.log p ()) j = w (N - 1 - j) / Z := fun j => by
    unfold logit; rw [hval]
  have e1 : ∑ j : Fin N, (if k ≤ j then logit κ (E.val Real.log p ()) j else 0)
      = ∑ l ∈ range (N - k), w l / Z := by
    rw [← sum_fin_ge (fun l => w l / Z) k]
    exact sum_congr rfl fun j _ => by rw [hπ]
  have e2 : δ * ∑ j : Fin N, (if k ≤ j then logit κ (E.val Real.log p ()) j * E.EQ j else 0)
      = ∑ l ∈ range (N - k), w l / Z * (if l = 0 then 1 / 2 else 1) := by
    rw [← sum_fin_ge (fun l => w l / Z * (if l = 0 then 1 / 2 else 1)) k, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 := lad_EQ (β := β) (Y := Y) (W := W) hδ j
    by_cases h2 : k ≤ j
    · rw [ite_eq_left h2, ite_eq_left h2, hπ, ← h1, hE]; ring
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero]
  rw [hacc, sum_filter, sum_filter, hδE, e1, e2]
  have hNk : N - (k : ℕ) = (N - 1 - k) + 1 := by have := k.isLt; omega
  have hS := lad_snd κ W z (N - 1 - k + 1)
  have hSp : 0 < (lad κ W z (N - 1 - k + 1)).2 :=
    (ladW_pos κ W z 0).trans_le (ladW_le κ W z _)
  rw [hNk]
  have e3 : ∑ l ∈ range (N - 1 - k + 1), w l / Z * (if l = 0 then 1 / 2 else 1)
      = ∑ l ∈ range (N - 1 - k + 1), w l / Z - w 0 / (2 * Z) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, mul_one, ite_true]
    ring
  rw [← hw] at hS
  rw [e3, ← sum_div, ← hS]
  have hpk : p k = 1 - w 0 / (2 * (lad κ W z (N - 1 - k + 1)).2) := by
    rw [hp, hw]; exact ladP_eq _ _ _ _
  rw [hpk]
  field_simp

end

/-! ### Three solutions of the scalar equation -/

lemma lad_roots {N : ℕ} (hN : 1 ≤ N) {Y κ : ℝ} (hY : (N : ℝ) + 1 ≤ Y)
    (hneg : (ladD κ (ladC N Y) N).1 < 0) :
    ∃ z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧ (lad κ (ladV N Y) z₁ N).1 = Y ∧
      (lad κ (ladV N Y) z₂ N).1 = Y ∧ (lad κ (ladV N Y) z₃ N).1 = Y := by
  set F : ℝ → ℝ := fun z => (lad κ (ladV N Y) z N).1 with hF
  set z := ladC N Y 0 with hz
  have k0 : F z = Y := by
    show (lad κ (ladV N Y) z N).1 = Y
    rw [hz, lad_design N Y κ le_rfl]; unfold ladC; ring
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : ∀ r, F r ≤ r - N / 2 ∧ r - N ≤ F r := fun r =>
    ⟨(lad_range κ (ladV N Y) r N).2, (lad_range κ (ladV N Y) r N).1⟩
  have hzl : Y + N / 2 - 1 / 2 < z := by have := (hr z).1; rw [k0] at this; linarith
  have hzu : z < Y + N + 1 := by have := (hr z).2; rw [k0] at this; linarith
  have hcont : ContinuousOn F (Set.Icc (Y + N / 2 - 1 / 2) (Y + N + 1)) :=
    (continuousOn_lad κ (ladV N Y) N le_rfl).1.mono fun r hr => by
      have := hr.1; show (N : ℝ) < r; linarith
  have hder : HasDerivAt F _ z := (hasDerivAt_lad hY κ le_rfl).1
  have hslope : ∀ᶠ r in nhdsWithin z {z}ᶜ, slope F z r < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hder).eventually (gt_mem_nhds hneg)
  have hsl : ∀ r, slope F z r = (F r - Y) / (r - z) := fun r => by rw [slope_def_field, k0]
  obtain ⟨a, ha0, haz, haF⟩ : ∃ a, Y + N / 2 - 1 / 2 < a ∧ a < z ∧ Y < F a := by
    have q1 : ∀ᶠ r in nhdsWithin z (Set.Iio z), slope F z r < 0 :=
      hslope.filter_mono (nhdsWithin_mono z fun r hr => ne_of_lt hr)
    have q2 : ∀ᶠ r in nhdsWithin z (Set.Iio z), r ∈ Set.Ioo (Y + N / 2 - 1 / 2) z := Ioo_mem_nhdsLT hzl
    obtain ⟨r, r1, r2⟩ := (q1.and q2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [r2.2])))
  obtain ⟨b, hbz, hb0, hbF⟩ : ∃ b, z < b ∧ b < Y + N + 1 ∧ F b < Y := by
    have q1 : ∀ᶠ r in nhdsWithin z (Set.Ioi z), slope F z r < 0 :=
      hslope.filter_mono (nhdsWithin_mono z fun r hr => ne_of_gt hr)
    have q2 : ∀ᶠ r in nhdsWithin z (Set.Ioi z), r ∈ Set.Ioo z (Y + N + 1) := Ioo_mem_nhdsGT hzu
    obtain ⟨r, r1, r2⟩ := (q1.and q2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonneg (by linarith) (by linarith [r2.1])))
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc ha0.le
    (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
    (show Y ∈ Set.Icc (F (Y + N / 2 - 1 / 2)) (F a) from
      ⟨by linarith [(hr (Y + N / 2 - 1 / 2)).1], haF.le⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hb0.le
    (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
    (show Y ∈ Set.Icc (F b) (F (Y + N + 1)) from ⟨hbF.le, by linarith [(hr (Y + N + 1)).2]⟩)
  exact ⟨x, z, y, by linarith [hx.2], by linarith [hy.1], ex, k0, ey⟩

/-- Three solutions give three equilibria with pairwise different bids. -/
lemma lad_three {N : ℕ} (hN : 1 ≤ N) {β δ Y κ : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ)
    (hY : (N : ℝ) + 1 ≤ Y) (hneg : (ladD κ (ladC N Y) N).1 < 0) :
    ThreeEquilibria (ladEco N β δ Y (ladV N Y) hδ) (logit κ) Real.log := by
  obtain ⟨z₁, z₂, z₃, h12, h23, r1, r2, r3⟩ := lad_roots hN hY hneg
  obtain ⟨π₁, e1⟩ := lad_equilibrium hδ hβ r1
  obtain ⟨π₂, e2⟩ := lad_equilibrium hδ hβ r2
  obtain ⟨π₃, e3⟩ := lad_equilibrium hδ hβ r3
  have key : ∀ {z z' : ℝ}, (lad κ (ladV N Y) z N).1 = Y → (lad κ (ladV N Y) z' N).1 = Y →
      (fun k : Fin N => ladP κ (ladV N Y) z (N - 1 - k)) = (fun k : Fin N => ladP κ (ladV N Y) z' (N - 1 - k)) →
      z = z' := by
    intro z z' h h' hp
    have t1 := lad_cons (β := β) (W := ladV N Y) hδ h ⟨N - 1, by omega⟩
    have t2 := lad_cons (β := β) (W := ladV N Y) hδ h' ⟨N - 1, by omega⟩
    rw [hp, t2] at t1
    simp only [Nat.sub_self, lad_zero] at t1
    exact t1.symm
  exact ⟨(_, π₁), (_, π₂), (_, π₃), e1, e2, e3, fun h => h12.ne (key r1 r2 h),
    fun h => h23.ne (key r2 r3 h), fun h => (h12.trans h23).ne (key r1 r3 h)⟩

lemma slopeRange_log {Y w : ℝ} (hY : 0 < Y) :
    Economy.SlopeRange Real.log (1 / (Y + w)) (1 / Y - 1 / (Y + w)) (Set.Icc Y (Y + w)) := by
  intro c hc c' hc' hcc
  have h0 : 0 < c := hY.trans_le hc.1
  have h1 : 0 < c' := hY.trans_le hc'.1
  have e : Real.log c' - Real.log c = Real.log (c' / c) := (Real.log_div h1.ne' h0.ne').symm
  have e' : Real.log c' - Real.log c = -Real.log (c / c') := by
    rw [Real.log_div h0.ne' h1.ne']; ring
  have a1 := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  have a2 := Real.log_le_sub_one_of_pos (div_pos h0 h1)
  have b1 : c' / c - 1 = (c' - c) / c := by field_simp
  have b2 : c / c' - 1 = -((c' - c) / c') := by field_simp; ring
  have hd : 0 ≤ c' - c := sub_nonneg.2 hcc
  have d1 : (c' - c) / c ≤ (c' - c) / Y := div_le_div_of_nonneg_left hd hY hc.1
  have d2 : (c' - c) / (Y + w) ≤ (c' - c) / c' := div_le_div_of_nonneg_left hd h1 hc'.2
  constructor
  · rw [e', one_div, inv_mul_eq_div]; linarith
  · rw [add_sub_cancel, e, one_div, inv_mul_eq_div]; linarith

lemma lad_antitone {N : ℕ} {β δ Y : ℝ} {W : ℕ → ℝ} (hδ : 0 < δ) : Antitone (ladEco N β δ Y W hδ).EQ := by
  intro i j hij
  have h1 := lad_EQ (β := β) (Y := Y) (W := W) hδ i
  have h2 := lad_EQ (β := β) (Y := Y) (W := W) hδ j
  refine le_of_mul_le_mul_left ?_ hδ
  rw [h1, h2]
  have hj := j.isLt
  have hij' : (i : ℕ) ≤ j := hij
  split_ifs with a b b <;> first | (norm_num; done) | (exfalso; omega)

/-- **Many equilibria above the threshold, every even number of levels.** For `n` even and all large
stakes `t` there is an economy with `N = n + 2` debt levels, known spending, bond values in
`[1/2, 1]`, logarithmic utility and logit choice, whose stakes index is between `N t / 2` and `N t`,
whose curvature index is at most `4 (N!)² N² / t ^ (N - 2)`, and which has three equilibria. -/
theorem threshold_even (n : ℕ) (hn : Even n) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∃ (E : Economy (Fin (n + 2)) Unit Unit) (κ m h : ℝ) (C : Set ℝ),
      0 < κ ∧ 0 < m ∧ 0 ≤ h ∧ E.β = β ∧ E.δ = δ ∧ (∀ x x', E.g x = E.g x') ∧
      (∀ j, E.resid ≤ E.debt j) ∧ Antitone E.EQ ∧ ConcaveOn ℝ C Real.log ∧
      Economy.SlopeRange Real.log m h C ∧
      (∀ j, 1 / 2 ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ 1 / 2 + 1 / 2) ∧
      (∀ p ∈ (box (1 / 2) (1 / 2) : Set (Fin (n + 2) → ℝ)), ∀ x j, E.cons p x j ∈ C) ∧
      ((n : ℝ) + 2) * t / 2 ≤ κ * m * (1 / 2) * E.size ∧ κ * m * (1 / 2) * E.size ≤ ((n : ℝ) + 2) * t ∧
      κ * h * (1 / 2) * E.size ≤ 4 * ((n + 2).factorial : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 / t ^ n ∧
      ThreeEquilibria E (logit κ) Real.log := by
  set a : ℝ := 1 / (4 * ((n + 2).factorial : ℝ) ^ 2) with ha
  have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have ha0 : 0 < a := by positivity
  have hs := tendsto_slope n
  rw [← ha, pow_succ, hn.neg_one_pow] at hs
  have ev := (hs.eventually (gt_mem_nhds (show (1 : ℝ) + 2 * (1 * -1) < 0 by norm_num))).and
    (((tendsto_ladY (N := n + 2) (by omega) ha0).eventually_ge_atTop (((n + 2 : ℕ) : ℝ) + 1)).and
      (eventually_ge_atTop 1))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ev
  refine ⟨max 1 t₀, le_max_left _ _, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ht₀ t ((le_max_right _ _).trans ht)
  set Y := ladY (n + 2) a t with hY
  set M : ℝ := ((n + 2 : ℕ) : ℝ) with hM
  have hM' : M = (n : ℝ) + 2 := by rw [hM]; push_cast; ring
  have hM2 : 2 ≤ M := by rw [hM']; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hY0 : 0 < Y := by linarith
  have ht0 : 0 < t := by linarith
  have hsz : (ladEco (n + 2) β δ Y (ladV (n + 2) Y) hδ).size = M := lad_size hδ
  refine ⟨ladEco (n + 2) β δ Y (ladV (n + 2) Y) hδ, 2 * t * Y, 1 / (Y + M), 1 / Y - 1 / (Y + M), Set.Icc Y (Y + M),
    by positivity, by positivity, ?_, rfl, rfl, fun _ _ => rfl, lad_issue hδ, lad_antitone hδ,
    strictConcaveOn_log_Ioi.concaveOn.subset (fun c hc => hY0.trans_le hc.1) (convex_Icc _ _),
    slopeRange_log hY0,
    fun j => ?_, fun p hp x j => ?_, ?_, ?_, ?_, lad_three (by omega) hβ.ne' hδ h2 h1⟩
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le hY0 (by linarith)
  · have := lad_EQ (β := β) (Y := Y) (W := ladV (n + 2) Y) hδ j
    show 1 / 2 ≤ δ * _ ∧ δ * _ ≤ _
    rw [this]; split_ifs <;> norm_num
  · have hb : ∀ k, 1 / 2 ≤ p k ∧ p k ≤ 1 / 2 + 1 / 2 := fun k => hp k trivial
    have hc : (ladEco (n + 2) β δ Y (ladV (n + 2) Y) hδ).cons p x j = Y + ∑ k : Fin (n + 2), if k ≤ j then p k else 0 := by
      rw [lad_cons_eq hδ]
      unfold Economy.revenue
      rw [sum_filter]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [lad_accept hδ k, lad_inc hδ k, mul_one]
      simp only [mem_filter, mem_univ, true_and]
    rw [hc]
    have u1 : 0 ≤ ∑ k : Fin (n + 2), if k ≤ j then p k else 0 :=
      sum_nonneg fun k _ => by split_ifs <;> linarith [(hb k).1]
    have u2 : ∑ k : Fin (n + 2), (if k ≤ j then p k else 0) ≤ M := by
      calc _ ≤ ∑ _k : Fin (n + 2), (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> linarith [(hb k).2]
        _ = M := by simp [hM]
    exact ⟨by linarith, by linarith⟩
  · rw [hsz, ← hM']
    have e : 2 * t * Y * (1 / (Y + M)) * (1 / 2) * M = M * t * (Y / (Y + M)) := by ring
    have : 1 / 2 ≤ Y / (Y + M) := by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
    rw [e]
    have q := mul_le_mul_of_nonneg_left this (show 0 ≤ M * t by positivity)
    linarith
  · rw [hsz, ← hM']
    have e : 2 * t * Y * (1 / (Y + M)) * (1 / 2) * M = M * t * (Y / (Y + M)) := by ring
    have : Y / (Y + M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [e]
    have q := mul_le_mul_of_nonneg_left this (show 0 ≤ M * t by positivity)
    linarith
  · rw [hsz, ← hM']
    have e : 2 * t * Y * (1 / Y - 1 / (Y + M)) * (1 / 2) * M = t * M ^ 2 / (Y + M) := by
      field_simp; ring
    have e2 : 4 * ((n + 2).factorial : ℝ) ^ 2 * M ^ 2 / t ^ n = t * M ^ 2 / Y := by
      have : Y = a * t ^ (n + 1) := rfl
      rw [this, ha]; field_simp; ring
    rw [e, e2]
    exact div_le_div_of_nonneg_left (by positivity) hY0 (by linarith)

/-! ### Uniqueness below the same order -/

section Below

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

/-- Some increment is executed at one debt level only. -/
lemma card_inner_lt [Nonempty ι] (E : Economy ι X S) : E.inner.card + 1 ≤ Fintype.card ι := by
  have hne : E.inner ≠ univ := by
    intro h
    have hm : ∀ k, k ∈ E.inner := fun k => h ▸ mem_univ k
    by_cases ht : E.resid ≤ E.debt (univ.max' univ_nonempty)
    · have := hm (univ.max' univ_nonempty)
      simp only [Economy.inner, mem_filter, mem_univ, true_and] at this
      obtain ⟨j, hj, hne⟩ := this
      rw [accept_issue E ht, mem_filter] at hj
      exact hne (le_antisymm (le_max' _ _ (mem_univ _)) hj.2)
    · push Not at ht
      have hb : E.debt (univ.min' univ_nonempty) < E.resid :=
        (E.debt_mono.monotone (min'_le _ _ (mem_univ _))).trans_lt ht
      have := hm (univ.min' univ_nonempty)
      simp only [Economy.inner, mem_filter, mem_univ, true_and] at this
      obtain ⟨j, hj, hne⟩ := this
      rw [accept_buyback E hb, mem_filter] at hj
      exact hne (le_antisymm hj.2 (min'_le _ _ (mem_univ _)))
  exact Finset.card_lt_univ_of_notMem (Classical.choose_spec (by
    by_contra h; push Not at h; exact hne (eq_univ_iff_forall.2 h) : ∃ k, k ∉ E.inner))

/-- **Uniqueness below the threshold.** With `N` debt levels, known spending, stakes index
`G = κ m D size ≥ 1` and curvature index `K = κ h D size`, the condition
`K * G ^ (N - 2) < (4 / 5) ^ (N - 1)` gives exactly one equilibrium. -/
theorem unique_below [Nonempty ι] {E : Economy ι X S} {κ m h l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    (hg : ∀ x x', E.g x = E.g x') (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hG : 1 ≤ κ * m * D * E.size)
    (hK : κ * h * D * E.size * (κ * m * D * E.size) ^ (Fintype.card ι - 2)
      < (4 / 5) ^ (Fintype.card ι - 1)) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  refine existsUnique_slope_prod hκ hm hh hu hg hQ hC ?_
  have hD : 0 ≤ D := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι); linarith [(hQ j).1, (hQ j).2]
  set N := Fintype.card ι with hN
  set G := κ * m * D * E.size with hGdef
  have hG0 : 0 < G := by linarith
  have h1 : ∏ k ∈ E.inner, (1 + κ * m * D / 4 * |E.inc k|) ≤ (5 / 4 * G) ^ (N - 1) := by
    calc ∏ k ∈ E.inner, (1 + κ * m * D / 4 * |E.inc k|)
        ≤ ∏ _k ∈ E.inner, (5 / 4 * G) := by
          refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
          have : |E.inc k| ≤ E.size :=
            single_le_sum (f := fun k => |E.inc k|) (fun _ _ => abs_nonneg _) (mem_univ k)
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ κ * m * D / 4 by positivity)
          rw [hGdef] at hG ⊢; linarith
      _ = (5 / 4 * G) ^ E.inner.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := card_inner_lt E; omega)
  have h2 : (5 / 4 * G) ^ (N - 1) ≤ (5 / 4) ^ (N - 1) * (G ^ (N - 2) * G) := by
    rw [mul_pow, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (by omega)) (by positivity)
  have h3 : h * G = m * (κ * h * D * E.size) := by rw [hGdef]; ring
  have h4 : (5 / 4 : ℝ) ^ (N - 1) * (4 / 5) ^ (N - 1) = 1 := by rw [← mul_pow]; norm_num
  have h5 : (0 : ℝ) < (5 / 4) ^ (N - 1) := by positivity
  have h6 := mul_lt_mul_of_pos_left hK h5
  rw [h4] at h6
  calc h * (∏ k ∈ E.inner, (1 + κ * m * D / 4 * |E.inc k|) - 1)
      ≤ h * ((5 / 4) ^ (N - 1) * (G ^ (N - 2) * G)) :=
        mul_le_mul_of_nonneg_left (by linarith) hh
    _ = m * ((5 / 4) ^ (N - 1) * (κ * h * D * E.size * G ^ (N - 2))) := by
        linear_combination ((5 / 4) ^ (N - 1) * G ^ (N - 2)) * h3
    _ < m * 1 := mul_lt_mul_of_pos_left h6 hm
    _ = m := mul_one m

end Below

/-- **Exact order of the curvature threshold for an even number `N = n + 2` of debt levels.**
Write `G = κ m D size` for the stakes index and `K = κ h D size` for the curvature index. Below
`K * G ^ (N - 2) = (4 / 5) ^ (N - 1)` every economy with known spending has exactly one equilibrium;
at arbitrarily large stakes there are economies with `K * G ^ (N - 2) ≤ 4 (N!)² N ^ N` and three, with issuance only, concave utility
and bond values that do not increase with debt. -/
theorem threshold_order (n : ℕ) (hn : Even n) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    (∀ (X S : Type) [Fintype X] [Fintype S] (E : Economy (Fin (n + 2)) X S) (κ m h l D : ℝ)
      (u : ℝ → ℝ) (C : Set ℝ), 0 ≤ κ → 0 < m → 0 ≤ h → Economy.SlopeRange u m h C →
      (∀ x x', E.g x = E.g x') → (∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) →
      (∀ p ∈ (box l D : Set (Fin (n + 2) → ℝ)), ∀ x j, E.cons p x j ∈ C) →
      1 ≤ κ * m * D * E.size →
      κ * h * D * E.size * (κ * m * D * E.size) ^ n < (4 / 5) ^ (n + 1) →
      ∃! e : (Fin (n + 2) → ℝ) × (X → Fin (n + 2) → ℝ), IsEquilibrium E (logit κ) u e.1 e.2) ∧
    ∀ G₀ : ℝ, ∃ (E : Economy (Fin (n + 2)) Unit Unit) (κ m h : ℝ) (C : Set ℝ),
      0 < κ ∧ 0 < m ∧ 0 ≤ h ∧ E.β = β ∧ E.δ = δ ∧ Economy.SlopeRange Real.log m h C ∧
      (∀ x x', E.g x = E.g x') ∧ (∀ j, E.resid ≤ E.debt j) ∧ Antitone E.EQ ∧ ConcaveOn ℝ C Real.log ∧
      (∀ j, 1 / 2 ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ 1 / 2 + 1 / 2) ∧
      (∀ p ∈ (box (1 / 2) (1 / 2) : Set (Fin (n + 2) → ℝ)), ∀ x j, E.cons p x j ∈ C) ∧
      G₀ ≤ κ * m * (1 / 2) * E.size ∧
      κ * h * (1 / 2) * E.size * (κ * m * (1 / 2) * E.size) ^ n
        ≤ 4 * ((n + 2).factorial : ℝ) ^ 2 * ((n : ℝ) + 2) ^ (n + 2) ∧
      ThreeEquilibria E (logit κ) Real.log := by
  refine ⟨fun X S _ _ E κ m h l D u C hκ hm hh hu hg hQ hC hG hK =>
    unique_below hκ hm hh hu hg hQ hC hG (by simpa using hK), fun G₀ => ?_⟩
  obtain ⟨t₀, ht₀, H⟩ := threshold_even n hn hβ hδ
  obtain ⟨E, κ, m, h, C, hκ, hm, hh, e1, e2, hg, hiss, hanti, hcon, hu, hQ, hC, g1, g2, k1, h3⟩ :=
    H (max t₀ G₀) (le_max_left _ _)
  set t := max t₀ G₀ with ht
  have ht0 : 0 < t := by have := le_max_left t₀ G₀; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨E, κ, m, h, C, hκ, hm, hh, e1, e2, hu, hg, hiss, hanti, hcon, hQ, hC, ?_, ?_, h3⟩
  · have := le_max_right t₀ G₀
    have q : 0 ≤ (n : ℝ) * t := by positivity
    linarith
  · have hs := E.size_nonneg
    calc _ ≤ 4 * ((n + 2).factorial : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 / t ^ n * (((n : ℝ) + 2) * t) ^ n :=
          mul_le_mul k1 (pow_le_pow_left₀ (by positivity) g2 n) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, pow_add]; field_simp

end OR02
