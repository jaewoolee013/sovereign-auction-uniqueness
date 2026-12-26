import OR02Parity
import OR02Order
import OR01Ratio

/-!
# O-R02, uniqueness for an odd number of debt levels

Issuance only, known spending, logit choice, concave utility and discounted bond values that do not
increase with debt. For odd `N` the curvature index may be as large as a constant times
`(1 + stakes) ^ (-(N - 3))`, one power more than what is possible for `N + 1` or `N - 1`
levels in general.
-/

open Finset

namespace OR02

open OR01 OR01.Economy

section Known

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

lemma cons_known {E : Economy ι X S} (hg : ∀ x x', E.g x = E.g x') (p : ι → ℝ) (x x' : X) :
    E.cons p x = E.cons p x' := by funext j; unfold Economy.cons; rw [hg x x']

/-- With known spending and logit choice a bid is a weighted average of bond values. -/
lemma bidMap_known [Nonempty ι] {E : Economy ι X S} (hg : ∀ x x', E.g x = E.g x') (κ : ℝ) (u : ℝ → ℝ)
    (p : ι → ℝ) (x : X) (k : ι) :
    E.bidMap (logit κ) u p k
      = avg (E.accept k) (fun j => Real.exp (κ * E.val u p x j)) (fun j => E.δ * E.EQ j) := by
  set Z := ∑ i, Real.exp (κ * E.val u p x i) with hZ
  have hZp : 0 < Z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have hv : ∀ x' j, logit κ (E.val u p x') j = Real.exp (κ * E.val u p x j) / Z := by
    intro x' j
    have : E.val u p x' = E.val u p x := by
      funext j; unfold Economy.val; rw [cons_known hg p x' x]
    rw [this]; rfl
  have hw : ∀ f : ι → ℝ, ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight (logit κ) u p z * f z.2
      = (∑ j ∈ E.accept k, Real.exp (κ * E.val u p x j) * f j) / Z := by
    intro f
    rw [sum_product]
    have : ∀ x' ∈ (univ : Finset X), ∑ j ∈ E.accept k, E.weight (logit κ) u p (x', j) * f j
        = E.μ x' * ((∑ j ∈ E.accept k, Real.exp (κ * E.val u p x j) * f j) / Z) := by
      intro x' _
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold Economy.weight; simp only; rw [hv]; ring
    rw [sum_congr rfl this, ← sum_mul, E.μ_sum, one_mul]
  have h1 := hw (fun _ => 1)
  simp only [mul_one] at h1
  have hs : 0 < ∑ j ∈ E.accept k, Real.exp (κ * E.val u p x j) :=
    sum_pos (fun j _ => Real.exp_pos _) (E.accept_nonempty k)
  unfold Economy.bidMap avg
  rw [hw (fun j => E.δ * E.EQ j), h1, div_div_div_cancel_right₀ hZp.ne']

end Known

section Odd

variable {N : ℕ} {X S : Type*} [Fintype X] [Fintype S]

/-- The debt level at position `i` from the top. -/
def lev (hN : 0 < N) (i : ℕ) : Fin N := ⟨N - 1 - i, by omega⟩

lemma sum_lev (hN : 0 < N) {i : ℕ} (hi : i < N) (G : Fin N → ℝ) :
    ∑ j ∈ univ.filter (lev hN i ≤ ·), G j = ∑ l ∈ range (i + 1), G (lev hN l) := by
  have h := sum_fin_ge (fun l => G (lev hN l)) (lev hN i)
  rw [sum_filter]
  have e : N - ((lev hN i : Fin N) : ℕ) = i + 1 := by show N - (N - 1 - i) = i + 1; omega
  rw [e] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have : lev hN (N - 1 - j) = j := Fin.ext (by show N - 1 - (N - 1 - (j : ℕ)) = j; have := j.isLt; omega)
  rw [this]

/-- Secant slope between consumption `c` and `c + d`. -/
noncomputable def secant (u : ℝ → ℝ) (m c d : ℝ) : ℝ := if d = 0 then m else (u (c + d) - u c) / d

lemma secant_mul (u : ℝ → ℝ) (m c d : ℝ) : secant u m c d * d = u (c + d) - u c := by
  unfold secant
  split_ifs with h
  · subst h; simp
  · field_simp

lemma secant_mem {u : ℝ → ℝ} {m h : ℝ} {C : Set ℝ} (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C)
    {c d : ℝ} (hc : c ∈ C) (hd : c + d ∈ C) : m ≤ secant u m c d ∧ secant u m c d ≤ m + h := by
  unfold secant
  split_ifs with h0
  · constructor <;> linarith
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · obtain ⟨h1, h2⟩ := hu _ hd _ hc (by linarith)
      rw [show c - (c + d) = -d by ring] at h1 h2
      rw [le_div_iff_of_neg hneg, div_le_iff_of_neg hneg]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hu _ hc _ hd (by linarith)
      rw [show c + d - c = d by ring] at h1 h2
      rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
      constructor <;> linarith

lemma secant_mono {u : ℝ → ℝ} {C : Set ℝ} (hu : ConcaveOn ℝ C u) (m : ℝ) {a b d : ℝ} (hab : a ≤ b)
    (hd : d ≠ 0) (ha : a ∈ C) (hb : b ∈ C) (had : a + d ∈ C) (hbd : b + d ∈ C) :
    secant u m b d ≤ secant u m a d := by
  unfold secant
  rw [ite_eq_right hd, ite_eq_right hd]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rw [div_le_div_right_of_neg hneg]
    have := concave_shift hu (a := a + d) (b := b + d) (d := -d) (by linarith) (by linarith) had
      (by simpa using hb)
    simp only [add_neg_cancel_right] at this
    linarith
  · exact div_le_div_of_nonneg_right (concave_shift hu hab hpos ha hbd) hpos.le

/-- **At most one equilibrium, odd number of levels.** -/
theorem bids_unique_odd (hN : Odd N) {E : Economy (Fin N) X S} {κ m h l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : Economy.SlopeRange u m h C) (hcon : ConcaveOn ℝ C u)
    (hg : ∀ x x', E.g x = E.g x') (hiss : ∀ j, E.resid ≤ E.debt j) (hl : 0 ≤ l)
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) (hanti : Antitone E.EQ)
    (hC : ∀ p ∈ (box l D : Set (Fin N → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : 4 ^ (N - 1) * (κ * h * D * E.size / 4) * (1 + κ * (m + h) * D * E.size / 4) ^ (N - 3) < 1)
    {p p' : Fin N → ℝ} (hp : p = E.bidMap (logit κ) u p) (hp' : p' = E.bidMap (logit κ) u p') :
    p' = p := by
  have hN0 : 0 < N := hN.pos
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  obtain ⟨x⟩ := E.nonempty_X
  have hD : 0 ≤ D := by have := hQ ⟨0, hN0⟩; linarith [this.1, this.2]
  have hpb : p ∈ (box l D : Set (Fin N → ℝ)) := by rw [hp]; exact E.bidMap_mem_box (logit_pos κ) u p hQ
  have hpb' : p' ∈ (box l D : Set (Fin N → ℝ)) := by
    rw [hp']; exact E.bidMap_mem_box (logit_pos κ) u p' hQ
  have hacc : ∀ k, E.accept k = univ.filter (k ≤ ·) := fun k => accept_issue E (hiss k)
  have hinc : ∀ k, 0 ≤ E.inc k := fun k => E.inc_nonneg (hiss k)
  have hsize : ∀ k, E.inc k ≤ E.size := fun k => (le_abs_self _).trans
    (single_le_sum (f := fun k => |E.inc k|) (fun _ _ => abs_nonneg _) (mem_univ k))
  set q : Fin N → ℝ := fun j => E.δ * E.EQ j with hq
  have hqa : Antitone q := fun a b hab => mul_le_mul_of_nonneg_left (hanti hab) E.δ_pos.le
  have hqD : ∀ i j, q i - q j ≤ D := fun i j => by linarith [(hQ i).2, (hQ j).1]
  -- changes of consumption
  set d : Fin N → ℝ := fun j => E.revenue p' j - E.revenue p j with hd
  have hcd : ∀ j, E.cons p x j + d j = E.cons p' x j := fun j => by
    simp only [hd]; unfold Economy.cons; ring
  set σ : Fin N → ℝ := fun j => secant u m (E.cons p x j) (d j) with hσ
  have hcC : ∀ j, E.cons p x j ∈ C := fun j => hC p hpb x j
  have hcC' : ∀ j, E.cons p x j + d j ∈ C := fun j => by rw [hcd]; exact hC p' hpb' x j
  have hσm : ∀ j, m ≤ σ j ∧ σ j ≤ m + h := fun j => secant_mem hh hu (hcC j) (hcC' j)
  -- changes of bids
  have hbid : ∀ k, ∃ θ : Fin N → ℝ, (∀ i ∈ E.accept k, 0 < θ i) ∧ ∑ i ∈ E.accept k, θ i = 1 ∧
      p' k - p k = ∑ i ∈ E.accept k, θ i * (q i - ∑ j ∈ E.accept k, θ j * q j) * (κ * σ i * d i) := by
    intro k
    obtain ⟨θ, h1, h2, h3⟩ := avg_mvt (E.accept_nonempty k) (fun j => Real.exp (κ * E.val u p x j)) q
      (fun j => κ * σ j * d j) (fun _ _ => Real.exp_pos _)
    refine ⟨θ, h1, h2, ?_⟩
    rw [← h3]
    have e1 : p k = _ := (congrFun hp k).trans (bidMap_known hg κ u p x k)
    have e2 : p' k = _ := (congrFun hp' k).trans (bidMap_known hg κ u p' x k)
    rw [e1, e2]
    congr 2
    funext j
    rw [← Real.exp_add]
    congr 1
    have := secant_mul u m (E.cons p x j) (d j)
    rw [hcd] at this
    unfold Economy.val
    simp only [hσ]
    rw [mul_assoc κ, this]; ring
  choose θ hθ0 hθ1 hθ using hbid
  set α : Fin N → Fin N → ℝ := fun k i => θ k i * (q i - ∑ j ∈ E.accept k, θ k j * q j) with hα
  have hαb : ∀ k, ∀ i ∈ E.accept k, |α k i| ≤ D / 4 := fun k i hi =>
    cov_coeff_bound (θ k) q (hθ0 k) (hθ1 k) (fun i _ j _ => hqD i j) hi
  have hα0 : ∀ k, ∑ i ∈ E.accept k, α k i = 0 := fun k => by
    simp only [hα, mul_sub, sum_sub_distrib, ← sum_mul, hθ1, one_mul, sub_self]
  have hαk : ∀ k, ∀ i ∈ E.accept k, (∀ j ∈ E.accept k, q j ≤ q i) → 0 ≤ α k i := by
    intro k i hi hmax
    refine mul_nonneg (hθ0 k i hi).le (sub_nonneg.2 ?_)
    calc ∑ j ∈ E.accept k, θ k j * q j ≤ ∑ j ∈ E.accept k, θ k j * q i :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (hθ0 k j hj).le
      _ = q i := by rw [← sum_mul, hθ1, one_mul]
  -- positions from the top
  set L := lev hN0 with hL
  have hLacc : ∀ {i l}, i < N → l ≤ i → L l ∈ E.accept (L i) := fun {i l} hi hl => by
    rw [hacc, mem_filter]; exact ⟨mem_univ _, by show N - 1 - i ≤ N - 1 - l; omega⟩
  set F : ℕ → ℝ := fun k => if hk : k < N then (p' ⟨k, hk⟩ - p ⟨k, hk⟩) * E.inc ⟨k, hk⟩ else 0 with hF
  have hdF : ∀ j : Fin N, d j = ∑ k ∈ range ((j : ℕ) + 1), F k := by
    intro j
    simp only [hd]
    rw [E.revenue_sub, ← sum_fin_le]
    refine sum_congr rfl fun k _ => ?_
    rw [hacc]; simp only [mem_filter, mem_univ, true_and, hF, k.isLt, dite_true]
  set e : ℕ → ℝ := fun i => ∑ k ∈ range (N - i), F k with he
  have heL : ∀ i < N, e i = d (L i) := fun i hi => by
    rw [hdF]; simp only [he]; congr 2; show N - i = N - 1 - i + 1; omega
  have hFL : ∀ i < N, F (N - 1 - i) = E.inc (L i) * ∑ l ∈ range (i + 1), α (L i) (L l) * (κ * σ (L l) * e l) := by
    intro i hi
    have h1 : F (N - 1 - i) = (p' (L i) - p (L i)) * E.inc (L i) := by
      simp only [hF, show N - 1 - i < N by omega, dite_true]; rfl
    rw [h1, hθ, mul_comm, hacc, sum_lev hN0 hi]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hl' := Nat.lt_succ_iff.1 (mem_range.1 hl)
    rw [heL l (by omega)]; simp only [hα, hacc]; rfl
  set A : ℕ → ℕ → ℝ := fun i l => E.inc (L i) * (α (L i) (L l) * (κ * σ (L l))) with hA
  set c : ℕ → ℕ → ℝ := fun i l => E.inc (L i) * (α (L i) (L l) * (κ * (σ (L l) - σ (L 0)))) with hc
  have hrec : ∀ i < N, e (i + 1) = e i - ∑ l ∈ range (i + 1), A i l * e l := by
    intro i hi
    have h1 : e i = e (i + 1) + F (N - 1 - i) := by
      simp only [he]
      rw [show N - i = (N - (i + 1)) + 1 by omega, sum_range_succ, show N - (i + 1) = N - 1 - i by omega]
    have h2 : ∑ l ∈ range (i + 1), A i l * e l = F (N - 1 - i) := by
      rw [hFL i hi, mul_sum]; exact sum_congr rfl fun l _ => by simp only [hA]; ring
    rw [h2]; linarith
  have hend : e N = 0 := by simp [he]
  -- the last value vanishes only if the first does
  have h0 : e 0 = 0 := by
    by_contra hne
    have hbound : ∀ i < N, ∀ l ≤ i, ∀ y B : ℝ, |y| ≤ B →
        |E.inc (L i) * (α (L i) (L l) * (κ * y))| ≤ κ * B * D * E.size / 4 := by
      intro i hi l hl y B hy
      rw [abs_mul (E.inc _), abs_mul (α _ _), abs_mul κ, abs_of_nonneg (hinc _), abs_of_nonneg hκ]
      have hB : 0 ≤ B := (abs_nonneg _).trans hy
      calc _ ≤ E.size * (D / 4 * (κ * B)) :=
            mul_le_mul (hsize _) (mul_le_mul (hαb _ _ (hLacc hi hl)) (mul_le_mul_of_nonneg_left hy hκ)
              (by positivity) (by positivity)) (by positivity) E.size_nonneg
        _ = _ := by ring
    have hdiag : ∀ i < N, 0 ≤ α (L i) (L i) := fun i hi =>
      hαk _ _ (hLacc hi le_rfl) fun j hj => hqa (by rw [hacc, mem_filter] at hj; exact hj.2)
    refine hne (parity hN (A := A) (c := c) (g := κ * (m + h) * D * E.size / 4)
      (k := κ * h * D * E.size / 4) (by have := E.size_nonneg; positivity)
      (by have := E.size_nonneg; positivity) hrec (fun i hi l hl => ?_) (fun i hi => ?_)
      (fun i hi => ?_) (fun i hi l hl => ?_) (fun i hi => ?_) (fun h1 => ?_) hsmall hend)
    · exact hbound i hi l hl _ _ (abs_le.2 ⟨by linarith [(hσm (L l)).1], (hσm (L l)).2⟩)
    · exact mul_nonneg (hinc _) (mul_nonneg (hdiag i hi) (mul_nonneg hκ (hm.trans (hσm _).1)))
    · have h1 := hα0 (L i)
      rw [hacc, sum_lev hN0 hi] at h1
      have h2 : ∑ l ∈ range (i + 1), (A i l - c i l) = E.inc (L i) * (κ * σ (L 0)) * 0 := by
        rw [← h1, mul_sum]
        exact sum_congr rfl fun l _ => by simp only [hA, hc]; ring
      rw [mul_zero, sum_sub_distrib] at h2; linarith
    · refine hbound i hi l hl _ _ (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [(hσm (L l)).1, (hσm (L l)).2, (hσm (L 0)).1, (hσm (L 0)).2]
    · simp [hc]
    · refine mul_nonneg (hinc _) (mul_nonneg (hdiag 1 h1) (mul_nonneg hκ (sub_nonneg.2 ?_)))
      -- the two top positions move together
      have hA0 : A 0 0 = 0 := by
        have h2 := hα0 (L 0)
        rw [hacc, sum_lev hN0 hN0, zero_add, sum_range_one] at h2
        simp only [hA]; rw [h2]; ring
      have he1 : e 1 = e 0 := by
        have := hrec 0 hN0
        rw [zero_add, sum_range_one, hA0] at this; linarith
      have hd0 : d (L 0) = e 0 := (heL 0 hN0).symm
      have hd1 : d (L 1) = e 0 := by rw [← heL 1 h1, he1]
      have hcle : E.cons p x (L 1) ≤ E.cons p x (L 0) := by
        unfold Economy.cons
        have : E.revenue p (L 1) ≤ E.revenue p (L 0) := by
          unfold Economy.revenue
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ =>
            mul_nonneg (hl.trans (hpb k trivial).1) (hinc k)
          simp only [mem_filter, mem_univ, true_and, hacc] at hk ⊢
          exact hk.trans (by show N - 1 - 1 ≤ N - 1 - 0; omega)
        linarith
      simp only [hσ]
      rw [hd0, hd1]
      have a1 := hcC' (L 1); have a0 := hcC' (L 0)
      rw [hd1] at a1; rw [hd0] at a0
      exact secant_mono hcon m hcle hne (hcC _) (hcC _) a1 a0
  -- then everything vanishes
  have hall : ∀ i ≤ N, e i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · exact h0
      · rw [hrec i (by omega), ih i (by omega) (by omega), sum_eq_zero fun l hl => ?_, sub_zero]
        rw [ih l (mem_range.1 hl) (by have := mem_range.1 hl; omega), mul_zero]
  have hd00 : ∀ j, d j = 0 := by
    intro j
    have hj := j.isLt
    have h1 := heL (N - 1 - j) (by omega)
    rw [hall _ (by omega)] at h1
    have : L (N - 1 - j) = j := Fin.ext (by show N - 1 - (N - 1 - (j : ℕ)) = j; omega)
    rw [this] at h1; exact h1.symm
  funext k
  have := hθ k
  rw [sum_eq_zero fun i _ => by rw [hd00 i]; ring] at this
  linarith

end Odd

end OR02
