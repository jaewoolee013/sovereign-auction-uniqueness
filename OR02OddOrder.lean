import OR02Exist

/-!
# O-R02, exact order of the curvature threshold for an odd number of debt levels

A design for `n + 2` levels, `n` even, with one more savings level that is almost never chosen. It
matches the bound of `existsUnique_odd` up to a constant.
-/

open Finset Filter Topology

namespace OR02

open OR01 OR01.Economy

/-- Three crossings from the signs at four points. -/
lemma three_cross {F : ℝ → ℝ} {lo a b hi Y : ℝ} (hc : ContinuousOn F (Set.Icc lo hi)) (h1 : lo < a)
    (h2 : a < b) (h3 : b < hi) (f1 : F lo < Y) (f2 : Y < F a) (f3 : F b < Y) (f4 : Y < F hi) :
    ∃ x y z, lo < x ∧ x < y ∧ y < z ∧ F x = Y ∧ F y = Y ∧ F z = Y := by
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo h1.le
    (hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))) ⟨f1, f2⟩
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' h2.le
    (hc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) ⟨f3, f2⟩
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo h3.le
    (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) ⟨f3, f4⟩
  exact ⟨x, y, z, hx.1, hx.2.trans hy.1, hy.2.trans hz.1, ex, ey, ez⟩

lemma lad_congr {κ : ℝ} {V V' : ℕ → ℝ} (z : ℝ) {i : ℕ} (h : ∀ l < i, V l = V' l) :
    lad κ V z i = lad κ V' z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun l hl => h l (by omega)
    simp only [lad]
    rw [h1, h 0 (Nat.succ_pos i), h i (Nat.lt_succ_self i)]

/-- Continuation values with one more level at the bottom. -/
noncomputable def ladV' (M : ℕ) (Y A : ℝ) (i : ℕ) : ℝ := if i < M then ladV M Y i else A

lemma lad_last {M : ℕ} (hM : 0 < M) (κ Y A z : ℝ) :
    (lad κ (ladV' M Y A) z (M + 1)).1 = (lad κ (ladV M Y) z M).1
      - (1 - ladW κ (ladV M Y) z 0 / (2 * ((lad κ (ladV M Y) z M).2
        + Real.exp (κ * (Real.log (lad κ (ladV M Y) z M).1 + A))))) := by
  have h : lad κ (ladV' M Y A) z M = lad κ (ladV M Y) z M :=
    lad_congr z fun l hl => by unfold ladV'; rw [ite_eq_left hl]
  have e0 : ladV' M Y A 0 = ladV M Y 0 := by unfold ladV'; rw [ite_eq_left hM]
  have e1 : ladV' M Y A M = A := by unfold ladV'; rw [ite_eq_right (lt_irrefl M)]
  simp only [lad, h, e0, e1]
  rfl

/-- As the last level becomes unattractive, consumption at the end of the recursion converges. -/
lemma tendsto_last {M : ℕ} (hM : 0 < M) {κ : ℝ} (hκ : 0 < κ) (Y z : ℝ) :
    Tendsto (fun A => (lad κ (ladV' M Y A) z (M + 1)).1) atBot
      (𝓝 (2 * (lad κ (ladV M Y) z M).1 - (lad κ (ladV M Y) z (M - 1)).1)) := by
  have h1 : (lad κ (ladV M Y) z M).1 = (lad κ (ladV M Y) z (M - 1)).1
      - (1 - ladW κ (ladV M Y) z 0 / (2 * (lad κ (ladV M Y) z M).2)) := by
    have := lad_fst κ (ladV M Y) z (M - 1)
    unfold ladP at this
    rwa [Nat.sub_add_cancel hM] at this
  have hS : 0 < (lad κ (ladV M Y) z M).2 := by
    have := (ladW_pos κ (ladV M Y) z 0).trans_le (ladW_le κ (ladV M Y) z (M - 1))
    rwa [Nat.sub_add_cancel hM] at this
  have e : 2 * (lad κ (ladV M Y) z M).1 - (lad κ (ladV M Y) z (M - 1)).1
      = (lad κ (ladV M Y) z M).1 - (1 - ladW κ (ladV M Y) z 0 / (2 * ((lad κ (ladV M Y) z M).2 + 0))) := by
    rw [add_zero]; linarith
  rw [e]
  simp only [lad_last hM]
  set c := Real.log (lad κ (ladV M Y) z M).1
  have hexp : Tendsto (fun A => Real.exp (κ * (c + A))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ c tendsto_id).const_mul_atBot hκ)
  exact tendsto_const_nhds.sub (tendsto_const_nhds.sub (tendsto_const_nhds.div
    ((tendsto_const_nhds.add hexp).const_mul 2) (by rw [add_zero]; positivity)))

/-- Slope of the limit at the design point, `n + 2` levels with `n` even. -/
lemma tendsto_slope_last (n : ℕ) (hn : Even n) :
    Tendsto (fun t : ℝ =>
      2 * (ladD (2 * t * ladY (n + 2) (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) t)
        (ladC (n + 2) (ladY (n + 2) (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) t)) (n + 2)).1
      - (ladD (2 * t * ladY (n + 2) (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) t)
        (ladC (n + 2) (ladY (n + 2) (1 / (4 * ((n + 2).factorial : ℝ) ^ 2)) t)) (n + 1)).1)
      atTop (𝓝 (-3)) := by
  have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := tendsto_slope n
  have h2 := (tendsto_ladD (N := n + 2) (by omega) (a := 1 / (4 * ((n + 2).factorial : ℝ) ^ 2))
    (by positivity) (n + 1)).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h2
  have h3 := (h1.const_mul 2).sub (h2.const_add 1)
  have e : 2 * (1 + 2 * (-1 : ℝ) ^ (n + 1)) - (1 + 0) = -3 := by rw [pow_succ, hn.neg_one_pow]; norm_num
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : t ^ (n + 2) / t ^ (n + 1) = t := by rw [pow_succ t (n + 1)]; field_simp
  rw [this, mul_inv_cancel_right₀ ht.ne']; ring

/-- Three solutions with one more level at the bottom. -/
lemma last_roots {n : ℕ} {Y κ : ℝ} (hκ : 0 < κ) (hY : ((n + 2 : ℕ) : ℝ) + 3 ≤ Y)
    (hneg : 2 * (ladD κ (ladC (n + 2) Y) (n + 2)).1 - (ladD κ (ladC (n + 2) Y) (n + 1)).1 < 0) :
    ∃ A z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧
      (lad κ (ladV' (n + 2) Y A) z₁ (n + 2 + 1)).1 = Y - (1 - 1 / (2 * ((n + 2 : ℕ) : ℝ))) ∧
      (lad κ (ladV' (n + 2) Y A) z₂ (n + 2 + 1)).1 = Y - (1 - 1 / (2 * ((n + 2 : ℕ) : ℝ))) ∧
      (lad κ (ladV' (n + 2) Y A) z₃ (n + 2 + 1)).1 = Y - (1 - 1 / (2 * ((n + 2 : ℕ) : ℝ))) := by
  set M := n + 2 with hM
  set Y₁ := Y - (1 - 1 / (2 * (M : ℝ))) with hY1
  have hM2 : (2 : ℝ) ≤ M := by rw [hM]; push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hu0 : 0 < 1 / (2 * (M : ℝ)) := by positivity
  have hu1 : 1 / (2 * (M : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set Φ : ℝ → ℝ := fun z => 2 * (lad κ (ladV M Y) z M).1 - (lad κ (ladV M Y) z (M - 1)).1 with hΦ
  set z := ladC M Y 0 with hz
  have hYM : (M : ℝ) + 1 ≤ Y := by linarith
  have k0 : Φ z = Y₁ := by
    simp only [hΦ]
    rw [hz, lad_design M Y κ le_rfl, lad_design M Y κ (Nat.sub_le M 1)]
    have h1 : ladR M = ladR (M - 1) + (1 - 1 / (2 * (M : ℝ))) := by
      have := ladR_succ (M - 1)
      rw [show M - 1 + 1 = M by omega] at this
      rw [this]; congr 4
      rw [show M - 1 = n + 1 by omega, hM]; push_cast; ring
    unfold ladC; rw [h1, hY1]; ring
  have hder : HasDerivAt Φ (2 * (ladD κ (ladC M Y) M).1 - (ladD κ (ladC M Y) (M - 1)).1) z :=
    ((hasDerivAt_lad hYM κ le_rfl).1.const_mul 2).sub (hasDerivAt_lad hYM κ (Nat.sub_le M 1)).1
  have hneg' : 2 * (ladD κ (ladC M Y) M).1 - (ladD κ (ladC M Y) (M - 1)).1 < 0 := hneg
  have hr : ∀ A r, (lad κ (ladV' M Y A) r (M + 1)).1 ≤ r - ((M : ℝ) + 1) / 2 ∧
      r - ((M : ℝ) + 1) ≤ (lad κ (ladV' M Y A) r (M + 1)).1 := fun A r => by
    have := lad_range κ (ladV' M Y A) r (M + 1)
    push_cast at this
    exact ⟨this.2, this.1⟩
  have hRM := ladR_range M
  -- range of the limit
  have hlim := fun r => tendsto_last (M := M) (by omega) hκ Y r
  have hΦr : ∀ r, Φ r ≤ r - ((M : ℝ) + 1) / 2 ∧ r - ((M : ℝ) + 1) ≤ Φ r := fun r =>
    ⟨le_of_tendsto (hlim r) (Eventually.of_forall fun A => (hr A r).1),
      ge_of_tendsto (hlim r) (Eventually.of_forall fun A => (hr A r).2)⟩
  set lo := Y₁ + ((M : ℝ) + 1) / 2 - 1 / 2 with hlo
  set hi := Y₁ + ((M : ℝ) + 1) + 1 with hhi
  have hzl : lo < z := by have := (hΦr z).1; rw [k0] at this; linarith
  have hzu : z < hi := by have := (hΦr z).2; rw [k0] at this; linarith
  have hslope : ∀ᶠ r in nhdsWithin z {z}ᶜ, slope Φ z r < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hder).eventually (gt_mem_nhds hneg')
  have hsl : ∀ r, slope Φ z r = (Φ r - Y₁) / (r - z) := fun r => by rw [slope_def_field, k0]
  obtain ⟨a, ha0, haz, haF⟩ : ∃ a, lo < a ∧ a < z ∧ Y₁ < Φ a := by
    have q1 : ∀ᶠ r in nhdsWithin z (Set.Iio z), slope Φ z r < 0 :=
      hslope.filter_mono (nhdsWithin_mono z fun r hr => ne_of_lt hr)
    have q2 : ∀ᶠ r in nhdsWithin z (Set.Iio z), r ∈ Set.Ioo lo z := Ioo_mem_nhdsLT hzl
    obtain ⟨r, r1, r2⟩ := (q1.and q2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [r2.2])))
  obtain ⟨b, hbz, hb0, hbF⟩ : ∃ b, z < b ∧ b < hi ∧ Φ b < Y₁ := by
    have q1 : ∀ᶠ r in nhdsWithin z (Set.Ioi z), slope Φ z r < 0 :=
      hslope.filter_mono (nhdsWithin_mono z fun r hr => ne_of_gt hr)
    have q2 : ∀ᶠ r in nhdsWithin z (Set.Ioi z), r ∈ Set.Ioo z hi := Ioo_mem_nhdsGT hzu
    obtain ⟨r, r1, r2⟩ := (q1.and q2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonneg (by linarith) (by linarith [r2.1])))
  obtain ⟨A, hA1, hA2⟩ := (((hlim a).eventually (lt_mem_nhds haF)).and
    ((hlim b).eventually (gt_mem_nhds hbF))).exists
  have hcont : ContinuousOn (fun r => (lad κ (ladV' M Y A) r (M + 1)).1) (Set.Icc lo hi) :=
    (continuousOn_lad κ (ladV' M Y A) (M + 1) le_rfl).1.mono fun r hr => by
      have := hr.1; show ((M + 1 : ℕ) : ℝ) < r; push_cast; linarith
  obtain ⟨x, y, w, -, h1, h2, e1, e2, e3⟩ := three_cross hcont ha0 (haz.trans hbz) hb0
    (show _ < Y₁ by linarith [(hr A lo).1]) hA1 hA2 (show Y₁ < _ by linarith [(hr A hi).2])
  exact ⟨A, x, y, w, h1, h2, e1, e2, e3⟩

/-- Three solutions give three equilibria, any continuation values. -/
lemma lad_three' {N : ℕ} (hN : 1 ≤ N) {β δ Y κ : ℝ} {W : ℕ → ℝ} (hβ : β ≠ 0) (hδ : 0 < δ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ < z₂) (h23 : z₂ < z₃) (r1 : (lad κ W z₁ N).1 = Y) (r2 : (lad κ W z₂ N).1 = Y)
    (r3 : (lad κ W z₃ N).1 = Y) :
    ThreeEquilibria (ladEco N β δ Y W hδ) (logit κ) Real.log := by
  obtain ⟨π₁, e1⟩ := lad_equilibrium hδ hβ r1
  obtain ⟨π₂, e2⟩ := lad_equilibrium hδ hβ r2
  obtain ⟨π₃, e3⟩ := lad_equilibrium hδ hβ r3
  have key : ∀ {z z' : ℝ}, (lad κ W z N).1 = Y → (lad κ W z' N).1 = Y →
      (fun k : Fin N => ladP κ W z (N - 1 - k)) = (fun k : Fin N => ladP κ W z' (N - 1 - k)) →
      z = z' := by
    intro z z' h h' hp
    have t1 := lad_cons (β := β) (W := W) hδ h ⟨N - 1, by omega⟩
    have t2 := lad_cons (β := β) (W := W) hδ h' ⟨N - 1, by omega⟩
    rw [hp, t2] at t1
    simp only [Nat.sub_self, lad_zero] at t1
    exact t1.symm
  exact ⟨(_, π₁), (_, π₂), (_, π₃), e1, e2, e3, fun h => h12.ne (key r1 r2 h),
    fun h => h23.ne (key r2 r3 h), fun h => (h12.trans h23).ne (key r1 r3 h)⟩

/-- Consumption of the ladder economy at bids in `[1/2, 1]`. -/
lemma lad_box {N : ℕ} {β δ Y : ℝ} {W : ℕ → ℝ} (hδ : 0 < δ) {p : Fin N → ℝ}
    (hp : p ∈ (box (1 / 2) (1 / 2) : Set (Fin N → ℝ))) (x : Unit) (j : Fin N) :
    (ladEco N β δ Y W hδ).cons p x j ∈ Set.Icc Y (Y + N) := by
  have hb : ∀ k, 1 / 2 ≤ p k ∧ p k ≤ 1 / 2 + 1 / 2 := fun k => hp k trivial
  have hc : (ladEco N β δ Y W hδ).cons p x j = Y + ∑ k : Fin N, if k ≤ j then p k else 0 := by
    rw [lad_cons_eq hδ]
    unfold Economy.revenue
    rw [sum_filter]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [lad_accept hδ k, lad_inc hδ k, mul_one]
    simp only [mem_filter, mem_univ, true_and]
  rw [hc]
  have u1 : 0 ≤ ∑ k : Fin N, if k ≤ j then p k else 0 :=
    sum_nonneg fun k _ => by split_ifs <;> linarith [(hb k).1]
  have u2 : ∑ k : Fin N, (if k ≤ j then p k else 0) ≤ N := by
    calc _ ≤ ∑ _k : Fin N, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> linarith [(hb k).2]
      _ = N := by simp
  exact ⟨by linarith, by linarith⟩

/-- **Many equilibria above the threshold, odd number of levels.** -/
theorem threshold_odd (n : ℕ) (hn : Even n) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∃ (E : Economy (Fin (n + 2 + 1)) Unit Unit) (κ m h : ℝ) (C : Set ℝ),
      0 < κ ∧ 0 < m ∧ 0 ≤ h ∧ E.β = β ∧ E.δ = δ ∧ C ⊆ Set.Ioi 0 ∧ Convex ℝ C ∧
      Economy.SlopeRange Real.log m h C ∧
      (∀ x x', E.g x = E.g x') ∧ (∀ j, E.resid ≤ E.debt j) ∧ Antitone E.EQ ∧
      (∀ j, 1 / 2 ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ 1 / 2 + 1 / 2) ∧
      (∀ p ∈ (box (1 / 2) (1 / 2) : Set (Fin (n + 2 + 1) → ℝ)), ∀ x j, E.cons p x j ∈ C) ∧
      ((n : ℝ) + 3) * t / 2 ≤ κ * m * (1 / 2) * E.size ∧ κ * m * (1 / 2) * E.size ≤ ((n : ℝ) + 3) * t ∧
      κ * h * (1 / 2) * E.size ≤ 8 * ((n + 2).factorial : ℝ) ^ 2 * ((n : ℝ) + 3) ^ 2 / t ^ n ∧
      ThreeEquilibria E (logit κ) Real.log := by
  set a : ℝ := 1 / (4 * ((n + 2).factorial : ℝ) ^ 2) with ha
  have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have ha0 : 0 < a := by positivity
  have hs := tendsto_slope_last n hn
  rw [← ha] at hs
  have ev := (hs.eventually (gt_mem_nhds (show (-3 : ℝ) < 0 by norm_num))).and
    (((tendsto_ladY (N := n + 2) (by omega) ha0).eventually_ge_atTop (((n + 2 : ℕ) : ℝ) + 3)).and
      (eventually_ge_atTop 1))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ev
  refine ⟨max 1 t₀, le_max_left _ _, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ht₀ t ((le_max_right _ _).trans ht)
  set Y := ladY (n + 2) a t with hY
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hY5 : (n : ℝ) + 5 ≤ Y := by push_cast at h2; linarith
  have hκ : 0 < 2 * t * Y := by have : 0 < Y := by linarith
                                positivity
  obtain ⟨A, z₁, z₂, z₃, h12, h23, r1, r2, r3⟩ := last_roots hκ h2 h1
  set M : ℝ := (n : ℝ) + 3 with hM
  have hM' : ((n + 2 + 1 : ℕ) : ℝ) = M := by rw [hM]; push_cast; ring
  set θ := 1 - 1 / (2 * ((n + 2 : ℕ) : ℝ)) with hθ
  have hθ0 : 0 ≤ θ := by
    have : 1 / (2 * ((n + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    linarith
  have hθ1 : θ ≤ 1 := by
    have : 0 ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by positivity
    linarith
  set Y₁ := Y - θ with hY1
  have hY10 : 0 < Y₁ := by linarith
  set E := ladEco (n + 2 + 1) β δ Y₁ (ladV' (n + 2) Y A) hδ with hE
  have hsz : E.size = M := by rw [hE, lad_size hδ, hM']
  have hp0 : 0 < Y₁ + M := by linarith
  refine ⟨E, 2 * t * Y, 1 / (Y₁ + M), 1 / Y₁ - 1 / (Y₁ + M), Set.Icc Y₁ (Y₁ + M), hκ, by positivity, ?_,
    rfl, rfl, fun c hc => hY10.trans_le hc.1, convex_Icc _ _, slopeRange_log hY10, fun _ _ => rfl,
    lad_issue hδ, lad_antitone hδ, fun j => ?_, fun p hp x j => ?_, ?_, ?_, ?_,
    lad_three' (by omega) hβ.ne' hδ h12 h23 r1 r2 r3⟩
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le hY10 (by linarith)
  · have := lad_EQ (β := β) (Y := Y₁) (W := ladV' (n + 2) Y A) hδ j
    show 1 / 2 ≤ δ * _ ∧ δ * _ ≤ _
    rw [this]; split_ifs <;> norm_num
  · have := lad_box (β := β) (Y := Y₁) (W := ladV' (n + 2) Y A) hδ hp x j
    rwa [hM'] at this
  · rw [hsz]
    have e : 2 * t * Y * (1 / (Y₁ + M)) * (1 / 2) * M = M * t * (Y / (Y₁ + M)) := by ring
    have : 1 / 2 ≤ Y / (Y₁ + M) := by rw [div_le_div_iff₀ two_pos hp0]; linarith
    rw [e]
    have q := mul_le_mul_of_nonneg_left this (show 0 ≤ M * t by positivity)
    linarith
  · rw [hsz]
    have e : 2 * t * Y * (1 / (Y₁ + M)) * (1 / 2) * M = M * t * (Y / (Y₁ + M)) := by ring
    have : Y / (Y₁ + M) ≤ 1 := by rw [div_le_one hp0]; linarith
    rw [e]
    have q := mul_le_mul_of_nonneg_left this (show 0 ≤ M * t by positivity)
    linarith
  · rw [hsz]
    have hY0 : 0 < Y := by linarith
    have e : 2 * t * Y * (1 / Y₁ - 1 / (Y₁ + M)) * (1 / 2) * M
        = t * M ^ 2 * (Y / (Y₁ + M)) * (1 / Y₁) := by
      field_simp; ring
    have e2 : 8 * ((n + 2).factorial : ℝ) ^ 2 * M ^ 2 / t ^ n = t * M ^ 2 * 1 * (2 / Y) := by
      have : Y = a * t ^ (n + 1) := rfl
      rw [this, ha]; field_simp; ring
    have q1 : Y / (Y₁ + M) ≤ 1 := by rw [div_le_one hp0]; linarith
    have q2 : 1 / Y₁ ≤ 2 / Y := by rw [div_le_div_iff₀ hY10 hY0]; linarith
    rw [e, e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left q1 (by positivity)) q2 (by positivity) (by positivity)

/-- **Exact order of the curvature threshold for an odd number `N = n + 3` of debt levels**, in
economies with issuance only, known spending, concave utility and nonnegative bond values that do not
increase with debt. Write `G = κ m D size` and `K = κ h D size`. If `K * G ^ (N - 3)` is below
`1 / (4 * 6 ^ (N - 3))` there is exactly one equilibrium. At arbitrarily large stakes there are
economies of the same class with `K * G ^ (N - 3) ≤ 8 ((N - 1)!)² N ^ (N - 1)` and three. -/
theorem threshold_order_odd (n : ℕ) (hn : Even n) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    (∀ (X S : Type) [Fintype X] [Fintype S] (E : Economy (Fin (n + 2 + 1)) X S) (κ m h l D : ℝ)
      (u : ℝ → ℝ) (C : Set ℝ), 0 ≤ κ → 0 ≤ m → 0 ≤ h → Economy.SlopeRange u m h C → ConcaveOn ℝ C u →
      (∀ x x', E.g x = E.g x') → (∀ j, E.resid ≤ E.debt j) → 0 ≤ l → Antitone E.EQ →
      (∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) →
      (∀ p ∈ (box l D : Set (Fin (n + 2 + 1) → ℝ)), ∀ x j, E.cons p x j ∈ C) →
      1 ≤ κ * m * D * E.size →
      κ * h * D * E.size * (κ * m * D * E.size) ^ n < 1 / (4 * 6 ^ n) →
      ∃! e : (Fin (n + 2 + 1) → ℝ) × (X → Fin (n + 2 + 1) → ℝ), IsEquilibrium E (logit κ) u e.1 e.2) ∧
    ∀ G₀ : ℝ, ∃ (E : Economy (Fin (n + 2 + 1)) Unit Unit) (κ m h : ℝ) (C : Set ℝ),
      0 < κ ∧ 0 < m ∧ 0 ≤ h ∧ E.β = β ∧ E.δ = δ ∧ Economy.SlopeRange Real.log m h C ∧
      ConcaveOn ℝ C Real.log ∧
      (∀ x x', E.g x = E.g x') ∧ (∀ j, E.resid ≤ E.debt j) ∧ Antitone E.EQ ∧
      (∀ j, 1 / 2 ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ 1 / 2 + 1 / 2) ∧
      (∀ p ∈ (box (1 / 2) (1 / 2) : Set (Fin (n + 2 + 1) → ℝ)), ∀ x j, E.cons p x j ∈ C) ∧
      G₀ ≤ κ * m * (1 / 2) * E.size ∧
      κ * h * (1 / 2) * E.size * (κ * m * (1 / 2) * E.size) ^ n
        ≤ 8 * ((n + 2).factorial : ℝ) ^ 2 * ((n : ℝ) + 3) ^ (n + 2) ∧
      ThreeEquilibria E (logit κ) Real.log := by
  constructor
  · intro X S _ _ E κ m h l D u C hκ hm hh hu hcon hg hiss hl hanti hQ hC hG hK
    have hN : Odd (n + 2 + 1) := by obtain ⟨m, hm⟩ := hn; exact ⟨m + 1, by omega⟩
    refine existsUnique_odd hN hκ hm hh hu hcon hg hiss hl hQ hanti hC ?_
    have hD : 0 ≤ D := by have := hQ ⟨0, by omega⟩; linarith [this.1, this.2]
    have hsz := E.size_nonneg
    set G := κ * m * D * E.size with hGd
    set K := κ * h * D * E.size with hKd
    have hK0 : 0 ≤ K := by positivity
    have h1 : 1 ≤ G ^ n := one_le_pow₀ hG
    have h6 : (1 : ℝ) ≤ 6 ^ n := one_le_pow₀ (by norm_num)
    have hK1 : K ≤ 1 := by
      have a1 : K ≤ K * G ^ n := le_mul_of_one_le_right hK0 h1
      have a2 : 1 / (4 * (6 : ℝ) ^ n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have e1 : 1 + κ * (m + h) * D * E.size / 4 = 1 + (G + K) / 4 := by rw [hGd, hKd]; ring
    have h2 : (1 + (G + K) / 4) ^ n ≤ (3 / 2 * G) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    rw [e1, show n + 2 + 1 - 1 = n + 2 from rfl, show n + 2 + 1 - 3 = n by omega]
    calc 4 ^ (n + 2) * (K / 4) * (1 + (G + K) / 4) ^ n
        ≤ 4 ^ (n + 2) * (K / 4) * (3 / 2 * G) ^ n := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * 6 ^ n * (K * G ^ n) := by
          have h64 : (6 : ℝ) ^ n = 4 ^ n * (3 / 2) ^ n := by rw [← mul_pow]; norm_num
          rw [mul_pow, pow_add, h64]; ring
      _ < 4 * 6 ^ n * (1 / (4 * 6 ^ n)) := mul_lt_mul_of_pos_left hK (by positivity)
      _ = 1 := by field_simp
  · intro G₀
    obtain ⟨t₀, ht₀, H⟩ := threshold_odd n hn hβ hδ
    obtain ⟨E, κ, m, h, C, hκ, hm, hh, e1, e2, hCp, hCc, hu, hg, hiss, hanti, hQ, hC, g1, g2, k1, h3⟩ :=
      H (max t₀ G₀) (le_max_left _ _)
    set t := max t₀ G₀ with ht
    have ht0 : 0 < t := by have := le_max_left t₀ G₀; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨E, κ, m, h, C, hκ, hm, hh, e1, e2, hu, (strictConcaveOn_log_Ioi.concaveOn).subset hCp hCc, hg,
      hiss, hanti, hQ, hC, ?_, ?_, h3⟩
    · have := le_max_right t₀ G₀
      have q : 0 ≤ (n : ℝ) * t := by positivity
      linarith
    · have hs := E.size_nonneg
      calc _ ≤ 8 * ((n + 2).factorial : ℝ) ^ 2 * ((n : ℝ) + 3) ^ 2 / t ^ n * (((n : ℝ) + 3) * t) ^ n :=
            mul_le_mul k1 (pow_le_pow_left₀ (by positivity) g2 n) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, pow_add]; field_simp

end OR02
