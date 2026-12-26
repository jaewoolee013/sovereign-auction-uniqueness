import OR02Odd

/-!
# O-R02, existence with known spending

Issuance only, known spending, logit choice, utility continuous on the feasible consumption levels:
an equilibrium exists without any smallness condition. The proof solves one scalar equation in
consumption at the top debt level.
-/

open Finset

namespace OR02

open OR01 OR01.Economy

/-- Consumption, weight sum and weighted bond value, computed downwards from the top position. -/
noncomputable def shoot (w : ℕ → ℝ → ℝ) (q s : ℕ → ℝ) (z : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (z, 0, 0)
  | i + 1 =>
    let P := shoot w q s z i
    (P.1 - s i * ((P.2.2 + w i P.1 * q i) / (P.2.1 + w i P.1)), P.2.1 + w i P.1, P.2.2 + w i P.1 * q i)

section

variable {w : ℕ → ℝ → ℝ} {q s : ℕ → ℝ}

lemma shoot_sum (z : ℝ) (i : ℕ) :
    (shoot w q s z i).2.1 = ∑ l ∈ range i, w l (shoot w q s z l).1 ∧
      (shoot w q s z i).2.2 = ∑ l ∈ range i, w l (shoot w q s z l).1 * q l := by
  induction i with
  | zero => simp [shoot]
  | succ i ih => rw [sum_range_succ, sum_range_succ, ← ih.1, ← ih.2]; exact ⟨rfl, rfl⟩

lemma shoot_step (z : ℝ) (i : ℕ) :
    (shoot w q s z (i + 1)).1 = (shoot w q s z i).1
      - s i * ((shoot w q s z (i + 1)).2.2 / (shoot w q s z (i + 1)).2.1) := rfl

lemma shoot_pos (hw : ∀ i c, 0 < w i c) (z : ℝ) (i : ℕ) : 0 < (shoot w q s z (i + 1)).2.1 := by
  rw [(shoot_sum z (i + 1)).1]; exact sum_pos (fun l _ => hw _ _) ⟨0, mem_range.2 (Nat.succ_pos i)⟩

lemma shoot_continuous (hw : ∀ i c, 0 < w i c) (hc : ∀ i, Continuous (w i)) (i : ℕ) :
    Continuous (fun z => (shoot w q s z i).1) ∧ Continuous (fun z => (shoot w q s z i).2.1) ∧
      Continuous (fun z => (shoot w q s z i).2.2) := by
  induction i with
  | zero => exact ⟨continuous_id, continuous_const, continuous_const⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hwi : Continuous fun z => w i (shoot w q s z i).1 := (hc i).comp h1
    have h2' : Continuous fun z => (shoot w q s z (i + 1)).2.1 := h2.add hwi
    have h3' : Continuous fun z => (shoot w q s z (i + 1)).2.2 := h3.add (hwi.mul continuous_const)
    exact ⟨h1.sub (continuous_const.mul (h3'.div h2' fun z => (shoot_pos hw z i).ne')), h2', h3'⟩

lemma shoot_bid (hw : ∀ i c, 0 < w i c) {l D : ℝ} {n : ℕ} (hq : ∀ i < n, l ≤ q i ∧ q i ≤ l + D) (z : ℝ)
    {i : ℕ} (hi : i < n) :
    l ≤ (shoot w q s z (i + 1)).2.2 / (shoot w q s z (i + 1)).2.1 ∧
      (shoot w q s z (i + 1)).2.2 / (shoot w q s z (i + 1)).2.1 ≤ l + D := by
  have h := avg_mem (s := range (i + 1)) ⟨0, mem_range.2 (Nat.succ_pos i)⟩
    (fun l => w l (shoot w q s z l).1) q (fun l _ => hw _ _) (l := l) (h := l + D)
    fun j hj => hq j (by have := mem_range.1 hj; omega)
  unfold avg at h
  rwa [← (shoot_sum z (i + 1)).1, ← (shoot_sum z (i + 1)).2] at h

lemma shoot_total (z : ℝ) (i j : ℕ) :
    (shoot w q s z i).1 = (shoot w q s z (i + j)).1
      + ∑ l ∈ range j, s (i + l) * ((shoot w q s z (i + l + 1)).2.2 / (shoot w q s z (i + l + 1)).2.1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := shoot_step (w := w) (q := q) (s := s) z (i + j)
    rw [ih, sum_range_succ, show i + (j + 1) = i + j + 1 from rfl, h]; ring

end

/-- The scalar equation has a solution. -/
lemma shoot_exists {w : ℕ → ℝ → ℝ} {q s : ℕ → ℝ} (hw : ∀ i c, 0 < w i c) (hc : ∀ i, Continuous (w i))
    (hs : ∀ i, 0 ≤ s i) {l D : ℝ} (hD : 0 ≤ D) {N : ℕ} (hq : ∀ i < N, l ≤ q i ∧ q i ≤ l + D) (Y : ℝ) :
    ∃ z, (shoot w q s z N).1 = Y := by
  set M := ∑ i ∈ range N, s i with hM
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => hs i
  have htot : ∀ z, z = (shoot w q s z N).1 + ∑ i ∈ range N,
      s i * ((shoot w q s z (i + 1)).2.2 / (shoot w q s z (i + 1)).2.1) := by
    intro z
    have := shoot_total (w := w) (q := q) (s := s) z 0 N
    simp only [zero_add] at this
    exact this
  have hb1 : ∀ z, l * M ≤ ∑ i ∈ range N,
      s i * ((shoot w q s z (i + 1)).2.2 / (shoot w q s z (i + 1)).2.1) := fun z => by
    rw [hM, mul_sum]
    exact sum_le_sum fun i hi => by
      have := mul_le_mul_of_nonneg_left (shoot_bid (s := s) hw hq z (mem_range.1 hi)).1 (hs i); linarith
  have hb2 : ∀ z, ∑ i ∈ range N,
      s i * ((shoot w q s z (i + 1)).2.2 / (shoot w q s z (i + 1)).2.1) ≤ (l + D) * M := fun z => by
    rw [hM, mul_sum]
    exact sum_le_sum fun i hi => by
      have := mul_le_mul_of_nonneg_left (shoot_bid (s := s) hw hq z (mem_range.1 hi)).2 (hs i); linarith
  have hlo : (shoot w q s (Y + l * M) N).1 ≤ Y := by linarith [htot (Y + l * M), hb1 (Y + l * M)]
  have hhi : Y ≤ (shoot w q s (Y + (l + D) * M) N).1 := by
    linarith [htot (Y + (l + D) * M), hb2 (Y + (l + D) * M)]
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show Y + l * M ≤ Y + (l + D) * M by nlinarith)
    (shoot_continuous (q := q) (s := s) hw hc N).1.continuousOn (show Y ∈ Set.Icc _ _ from ⟨hlo, hhi⟩)
  exact ⟨z, hz⟩

attribute [local irreducible] shoot

variable {N : ℕ} {X S : Type*} [Fintype X] [Fintype S]

lemma lev_lev (hN : 0 < N) (j : Fin N) : lev hN (N - 1 - j) = j :=
  Fin.ext (by show N - 1 - (N - 1 - (j : ℕ)) = j; have := j.isLt; omega)

/-- A solution of the scalar equation gives equilibrium bids. -/
lemma known_of_shoot (hN : 0 < N) {E : Economy (Fin N) X S} (κ : ℝ) {u : ℝ → ℝ}
    (hg : ∀ x x', E.g x = E.g x') (hiss : ∀ j, E.resid ≤ E.debt j) (x : X)
    {w : ℕ → ℝ → ℝ} {q s : ℕ → ℝ} (hq : ∀ i, q i = E.δ * E.EQ (lev hN i)) (hs : ∀ i, s i = E.inc (lev hN i))
    {z : ℝ} (hz : (shoot w q s z N).1 = E.y - E.g x - E.b0) {p : Fin N → ℝ}
    (hp : ∀ k : Fin N, p k = (shoot w q s z (N - 1 - k + 1)).2.2 / (shoot w q s z (N - 1 - k + 1)).2.1)
    (hw : ∀ i < N, w i (E.cons p x (lev hN i)) = Real.exp (κ * E.val u p x (lev hN i))) :
    p = E.bidMap (logit κ) u p := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hacc : ∀ k, E.accept k = univ.filter (k ≤ ·) := fun k => accept_issue E (hiss k)
  have hc : ∀ i < N, (shoot w q s z i).1 = E.cons p x (lev hN i) := by
    intro i hi
    have h1 := shoot_total (w := w) (q := q) (s := s) z i (N - i)
    rw [show i + (N - i) = N by omega, hz] at h1
    rw [h1]
    unfold Economy.cons Economy.revenue
    congr 1
    rw [sum_filter]
    have h2 := sum_fin_le (fun k => (shoot w q s z (N - 1 - k + 1)).2.2 / (shoot w q s z (N - 1 - k + 1)).2.1
      * s (N - 1 - k)) (lev hN i)
    have h3 : (∑ k, if lev hN i ∈ E.accept k then p k * E.inc k else 0)
        = ∑ k : Fin N, if k ≤ lev hN i then (shoot w q s z (N - 1 - k + 1)).2.2
          / (shoot w q s z (N - 1 - k + 1)).2.1 * s (N - 1 - k) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [hacc, hs, lev_lev, hp]
      simp only [mem_filter, mem_univ, true_and]
    rw [h3, h2, show ((lev hN i : Fin N) : ℕ) + 1 = N - i by show N - 1 - i + 1 = _; omega,
      ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [show i + (N - i - 1 - k) = N - 1 - k by omega]; ring
  funext k
  rw [bidMap_known hg κ u p x k, hp]
  have hk := k.isLt
  obtain ⟨h1, h2⟩ := shoot_sum (w := w) (q := q) (s := s) z (N - 1 - k + 1)
  unfold avg
  have e := fun G => sum_lev hN (show N - 1 - (k : ℕ) < N by omega) G
  rw [lev_lev] at e
  rw [h1, h2, hacc, e, e]
  have hv : ∀ i ∈ range (N - 1 - k + 1), w i (shoot w q s z i).1 = Real.exp (κ * E.val u p x (lev hN i)) :=
    fun i hi => by
      have hi' : i < N := by have := mem_range.1 hi; omega
      rw [hc i hi', hw i hi']
  rw [sum_congr rfl hv, sum_congr rfl fun i hi => by rw [hv i hi, hq i]]

/-- **Existence with known spending.** -/
theorem exists_known (hN : 0 < N) {E : Economy (Fin N) X S} (κ : ℝ) {l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hu : ContinuousOn u C) (hg : ∀ x x', E.g x = E.g x') (hiss : ∀ j, E.resid ≤ E.debt j)
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (Fin N → ℝ)), ∀ x j, E.cons p x j ∈ C) :
    ∃ p, p = E.bidMap (logit κ) u p := by
  obtain ⟨x⟩ := E.nonempty_X
  have hD : 0 ≤ D := by have := hQ ⟨0, hN⟩; linarith [this.1, this.2]
  have hacc : ∀ k, E.accept k = univ.filter (k ≤ ·) := fun k => accept_issue E (hiss k)
  have hinc : ∀ k, 0 ≤ E.inc k := fun k => E.inc_nonneg (hiss k)
  set Y := E.y - E.g x - E.b0 with hY
  set T : Fin N → ℝ := fun j => ∑ k, if k ≤ j then E.inc k else 0 with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => sum_nonneg fun k _ => by split_ifs; exacts [hinc k, le_rfl]
  have hcons : ∀ p : Fin N → ℝ, ∀ j, E.cons p x j = Y + ∑ k, if k ≤ j then p k * E.inc k else 0 := by
    intro p j
    unfold Economy.cons Economy.revenue
    rw [sum_filter]
    simp only [hacc, mem_filter, mem_univ, true_and]
    rfl
  have hin : ∀ p ∈ (box l D : Set (Fin N → ℝ)), ∀ j,
      E.cons p x j ∈ Set.Icc (Y + l * T j) (Y + (l + D) * T j) := by
    intro p hp j
    rw [hcons]
    simp only [hT, mul_sum]
    constructor <;> refine add_le_add le_rfl (sum_le_sum fun k _ => ?_) <;> split_ifs <;>
      first | exact mul_le_mul_of_nonneg_right (hp k trivial).1 (hinc k)
            | exact mul_le_mul_of_nonneg_right (hp k trivial).2 (hinc k) | simp
  have hle : ∀ j, Y + l * T j ≤ Y + (l + D) * T j := fun j => by nlinarith [hT0 j]
  have hIC : ∀ j, Set.Icc (Y + l * T j) (Y + (l + D) * T j) ⊆ C := by
    intro j c hc
    rcases (hT0 j).eq_or_lt with h0 | hpos
    · have h1 := hC (fun _ => l) (fun _ _ => ⟨le_rfl, by linarith⟩) x j
      have h2 := hin (fun _ => l) (fun _ _ => ⟨le_rfl, by linarith⟩) j
      rw [← h0] at hc h2
      simp only [mul_zero, add_zero, Set.Icc_self, Set.mem_singleton_iff] at hc h2
      rw [hc, ← h2]; exact h1
    · have h1 := hC (fun _ => (c - Y) / T j) (fun _ _ => ⟨by
        rw [le_div_iff₀ hpos]; linarith [hc.1], by rw [div_le_iff₀ hpos]; linarith [hc.2]⟩) x j
      have h2 : E.cons (fun _ => (c - Y) / T j) x j = c := by
        rw [hcons]
        have : (∑ k, if k ≤ j then (c - Y) / T j * E.inc k else 0) = (c - Y) / T j * T j := by
          simp only [hT, mul_sum]
          exact sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [this, div_mul_cancel₀ _ hpos.ne']; ring
      rwa [h2] at h1
  -- utility extended to all consumption levels
  set v : Fin N → ℝ → ℝ := fun j c => u (Set.projIcc _ _ (hle j) c) with hv
  have hvc : ∀ j, Continuous (v j) := fun j =>
    hu.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun c =>
      hIC j (Set.projIcc _ _ (hle j) c).2
  have hvI : ∀ j, ∀ c ∈ Set.Icc (Y + l * T j) (Y + (l + D) * T j), v j c = u c := fun j c hc => by
    simp only [hv]; rw [Set.projIcc_of_mem _ hc]
  clear_value v
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ → ℝ, ∀ i c, w i c = Real.exp (κ * (v (lev hN i) c + E.β * E.EV (lev hN i))) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ i, q i = E.δ * E.EQ (lev hN i) := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = E.inc (lev hN i) := ⟨_, fun _ => rfl⟩
  have hwp : ∀ i c, 0 < w i c := fun i c => by rw [hw]; exact Real.exp_pos _
  have hwc : ∀ i, Continuous (w i) := fun i => by
    rw [show w i = _ from funext (hw i)]
    exact Real.continuous_exp.comp (continuous_const.mul ((hvc _).add continuous_const))
  have hqb : ∀ i < N, l ≤ q i ∧ q i ≤ l + D := fun i _ => by rw [hq]; exact hQ _
  obtain ⟨z, hz⟩ := shoot_exists (s := s) hwp hwc (fun i => by rw [hs]; exact hinc _) hD hqb Y
  obtain ⟨p, hp⟩ : ∃ p : Fin N → ℝ, ∀ k : Fin N,
      p k = (shoot w q s z (N - 1 - k + 1)).2.2 / (shoot w q s z (N - 1 - k + 1)).2.1 := ⟨_, fun _ => rfl⟩
  have hpb : p ∈ (box l D : Set (Fin N → ℝ)) := fun k _ => by
    rw [hp]; exact shoot_bid hwp hqb z (by have := k.isLt; omega)
  refine ⟨p, known_of_shoot hN κ hg hiss x hq hs hz hp fun i _ => ?_⟩
  rw [hw, hvI _ _ (hin p hpb _)]; rfl

/-- **Uniqueness, odd number of levels.** Issuance only, known spending, logit choice, concave
utility with slopes in `[m, m + h]`, nonnegative discounted bond values with range `D` that do not
increase with debt. If
`4 ^ (N - 1) * (κ h D size / 4) * (1 + κ (m + h) D size / 4) ^ (N - 3) < 1`
there is exactly one equilibrium. For `N = 3` the condition does not involve the stakes. -/
theorem existsUnique_odd (hN : Odd N) {E : Economy (Fin N) X S} {κ m h l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C) (hcon : ConcaveOn ℝ C u)
    (hg : ∀ x x', E.g x = E.g x') (hiss : ∀ j, E.resid ≤ E.debt j) (hl : 0 ≤ l)
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) (hanti : Antitone E.EQ)
    (hC : ∀ p ∈ (box l D : Set (Fin N → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : 4 ^ (N - 1) * (κ * h * D * E.size / 4) * (1 + κ * (m + h) * D * E.size / 4) ^ (N - 3) < 1) :
    ∃! e : (Fin N → ℝ) × (X → Fin N → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN.pos⟩⟩
  obtain ⟨p, hp⟩ := exists_known hN.pos (E := E) κ (hu.nearLinear.continuousOn hh) hg hiss hQ hC
  refine ⟨(p, fun x j => logit κ (E.val u p x) j), (E.isEquilibrium_iff (logit_pos κ) u _ _).2 ⟨hp, rfl⟩, ?_⟩
  rintro ⟨p', π⟩ h'
  obtain ⟨h1, h2⟩ := (E.isEquilibrium_iff (logit_pos κ) u _ _).1 h'
  simp only at h1 h2
  have h3 := bids_unique_odd hN hκ hm hh hu hcon hg hiss hl hQ hanti hC hsmall hp h1
  rw [Prod.mk.injEq]
  exact ⟨h3, by rw [h2, h3]⟩

end OR02
