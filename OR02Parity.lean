import OR02Threshold
import OR01Softmax

/-!
# O-R02, parity of the number of debt levels: the recursion

When discounted bond values do not increase with debt, the leading term of the reaction of the last
position to the first has sign `(-1) ^ (N - 1)`. For odd `N` it cannot create a second equilibrium,
and the curvature needed for multiplicity goes up by one power of the stakes.
-/

open Finset

namespace OR02

open OR01

/-- The change of an average under a change `r` of the log weights is a weighted covariance. -/
lemma avg_mvt {α : Type*} {s : Finset α} (hs : s.Nonempty) (a q r : α → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    ∃ θ : α → ℝ, (∀ i ∈ s, 0 < θ i) ∧ ∑ i ∈ s, θ i = 1 ∧
      avg s (fun i => a i * Real.exp (r i)) q - avg s a q
        = ∑ i ∈ s, θ i * (q i - ∑ j ∈ s, θ j * q j) * r i := by
  set φ : ℝ → ℝ := fun t => (∑ i ∈ s, a i * Real.exp (t * r i) * q i)
    / ∑ i ∈ s, a i * Real.exp (t * r i) * 1 with hφ
  have hpos : ∀ t, 0 < ∑ i ∈ s, a i * Real.exp (t * r i) * 1 := fun t =>
    sum_pos (fun i hi => by have := ha i hi; positivity) hs
  have hder : ∀ t, HasDerivAt φ
      (((∑ i ∈ s, a i * Real.exp (t * r i) * (q i * r i)) * (∑ i ∈ s, a i * Real.exp (t * r i) * 1)
        - (∑ i ∈ s, a i * Real.exp (t * r i) * q i)
          * ∑ i ∈ s, a i * Real.exp (t * r i) * (1 * r i))
        / (∑ i ∈ s, a i * Real.exp (t * r i) * 1) ^ 2) t := fun t =>
    (hasDerivAt_expsum s a r q t).div (hasDerivAt_expsum s a r (fun _ => 1) t) (hpos t).ne'
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (fun x _ => (hder x).continuousAt.continuousWithinAt) (fun x _ => hder x)
  have h1 : φ 1 = avg s (fun i => a i * Real.exp (r i)) q := by simp [hφ, avg]
  have h0 : φ 0 = avg s a q := by simp [hφ, avg]
  rw [h1, h0, sub_zero, div_one] at ht
  set Z := ∑ i ∈ s, a i * Real.exp (t * r i) * 1 with hZ
  have hZp : 0 < Z := hpos t
  refine ⟨fun i => a i * Real.exp (t * r i) / Z, fun i hi => by have := ha i hi; positivity, ?_, ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq hZp.ne', hZ]; simp
  · rw [← ht]
    have e2 : ∑ i ∈ s, a i * Real.exp (t * r i) / Z * q i
        = (∑ i ∈ s, a i * Real.exp (t * r i) * q i) / Z := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [e2]
    set Q := ∑ i ∈ s, a i * Real.exp (t * r i) * q i
    clear_value Q
    have e : ∑ i ∈ s, a i * Real.exp (t * r i) / Z * (q i - Q / Z) * r i
        = (∑ i ∈ s, a i * Real.exp (t * r i) * (q i * r i)) / Z
          - Q / Z * ((∑ i ∈ s, a i * Real.exp (t * r i) * (1 * r i)) / Z) := by
      rw [sum_div, sum_div, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]; field_simp

/-- A covariance coefficient is at most a quarter of the range. -/
lemma cov_coeff_bound {α : Type*} [DecidableEq α] {s : Finset α} (θ q : α → ℝ) (h0 : ∀ i ∈ s, 0 < θ i)
    (h1 : ∑ i ∈ s, θ i = 1) {D : ℝ} (hq : ∀ i ∈ s, ∀ j ∈ s, q i - q j ≤ D) {i : α} (hi : i ∈ s) :
    |θ i * (q i - ∑ j ∈ s, θ j * q j)| ≤ D / 4 := by
  have hD : 0 ≤ D := by have := hq i hi i hi; linarith
  have e : q i - ∑ j ∈ s, θ j * q j = ∑ j ∈ s.erase i, θ j * (q i - q j) := by
    have : ∑ j ∈ s, θ j * (q i - q j) = q i - ∑ j ∈ s, θ j * q j := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    rw [← this, ← add_sum_erase _ _ hi]; simp
  have hr : ∑ j ∈ s.erase i, θ j = 1 - θ i := by
    rw [← h1, ← add_sum_erase _ _ hi]; ring
  have b : |q i - ∑ j ∈ s, θ j * q j| ≤ (1 - θ i) * D := by
    rw [e, ← hr, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hj' := mem_of_mem_erase hj
    rw [abs_mul, abs_of_pos (h0 j hj')]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hq j hj' i hi], hq i hi j hj'⟩) (h0 j hj').le
  rw [abs_mul, abs_of_pos (h0 i hi)]
  have := mul_le_mul_of_nonneg_left b (h0 i hi).le
  nlinarith [mul_nonneg hD (sq_nonneg (θ i - 1 / 2))]

/-- Moving two points of a concave function up by the same amount. -/
lemma concave_shift {u : ℝ → ℝ} {C : Set ℝ} (hu : ConcaveOn ℝ C u) {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (ha : a ∈ C) (hb : b + d ∈ C) : u (b + d) - u b ≤ u (a + d) - u a := by
  have hs : 0 < b - a + d := by linarith
  have hu2 := hu.2
  have h1 := @hu2 a ha (b + d) hb ((b - a) / (b - a + d)) (d / (b - a + d))
    (div_nonneg (by linarith) hs.le) (by positivity) (by field_simp)
  have h2 := @hu2 a ha (b + d) hb (d / (b - a + d)) ((b - a) / (b - a + d))
    (by positivity) (div_nonneg (by linarith) hs.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (b - a) / (b - a + d) * a + d / (b - a + d) * (b + d) = a + d := by field_simp; ring
  have e2 : d / (b - a + d) * a + (b - a) / (b - a + d) * (b + d) = b := by field_simp; ring
  rw [e1] at h1; rw [e2] at h2
  have e3 : (b - a) / (b - a + d) = 1 - d / (b - a + d) := by field_simp; ring
  rw [e3] at h1 h2
  linarith

/-- **The parity lemma.** A triangular recursion with rows of small sum and nonnegative diagonal.
If the first reaction has the right sign and the number of steps is odd, the last value cannot
vanish while the first does not, as long as `k (1 + g) ^ (N - 3)` is small. -/
lemma parity {N : ℕ} (hN : Odd N) {e : ℕ → ℝ} {A c : ℕ → ℕ → ℝ} {g k : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k)
    (he : ∀ i < N, e (i + 1) = e i - ∑ l ∈ range (i + 1), A i l * e l)
    (hA : ∀ i < N, ∀ l ≤ i, |A i l| ≤ g) (hdiag : ∀ i < N, 0 ≤ A i i)
    (hsum : ∀ i < N, ∑ l ∈ range (i + 1), A i l = ∑ l ∈ range (i + 1), c i l)
    (hc : ∀ i < N, ∀ l ≤ i, |c i l| ≤ k) (hc0 : ∀ i < N, c i 0 = 0) (hc1 : 1 < N → 0 ≤ c 1 1)
    (hsmall : 4 ^ (N - 1) * k * (1 + g) ^ (N - 3) < 1) (hend : e N = 0) : e 0 = 0 := by
  by_contra h0
  set W := 1 + g with hW
  have hW1 : 1 ≤ W := by linarith
  set D : ℕ → ℝ := fun i => e i / e 0 - 1 with hD
  have hrec : ∀ i < N, D (i + 1) = D i - ∑ l ∈ range (i + 1), (c i l + A i l * D l) := by
    intro i hi
    have e1 : ∑ l ∈ range (i + 1), (c i l + A i l * D l) = (∑ l ∈ range (i + 1), A i l * e l) / e 0 := by
      rw [sum_add_distrib, ← hsum i hi, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun l _ => by simp only [hD]; ring
    rw [e1]; simp only [hD]; rw [he i hi]; field_simp; ring
  have D0 : D 0 = 0 := by simp only [hD]; rw [div_self h0]; ring
  have D1 : 0 < N → D 1 = 0 := fun h => by
    rw [hrec 0 h]; simp [D0, hc0 0 h]
  have hDN : D N = -1 := by simp only [hD]; rw [hend]; ring
  -- structure of the deviations
  have key : ∀ i, 2 ≤ i → i ≤ N → |D i| ≤ 4 ^ (i - 1) * k * W ^ (i - 2) ∧
      ∃ a r : ℝ, 0 ≤ a ∧ D i = (-1) ^ (i + 1) * a + r ∧ |r| * W ≤ 4 ^ (i - 1) * k * W ^ (i - 2) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h2 hiN
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      rcases n with _ | n
      · have h := hrec 1 (by omega)
        rw [sum_range_succ, sum_range_one, D0, D1 (by omega), hc0 1 (by omega)] at h
        have h' : D 2 = -c 1 1 := by rw [show (2 : ℕ) = 1 + 1 from rfl, h]; ring
        have hb := hc 1 (by omega) 1 le_rfl
        refine ⟨?_, c 1 1, 0, hc1 (by omega), ?_, ?_⟩
        · rw [show 0 + 2 = 2 from rfl, h', abs_neg]; norm_num; linarith
        · rw [show 0 + 2 = 2 from rfl, h']; norm_num
        · norm_num; exact hk
      -- the step to `i = n + 3`
      · set j := n + 2 with hj
        have hjN : j < N := by omega
        obtain ⟨b1, a, r, ha, hDj, hr⟩ := ih j (by omega) (by omega) (by omega)
        simp only [show j - 1 = n + 1 by omega, show j - 2 = n by omega] at b1 hr
        -- all deviations before position `j`
        have hbl : ∀ l < j, |D l| * W ≤ 4 ^ (l - 1) * k * W ^ n := by
          intro l hl
          rcases l with _ | _ | l
          · rw [D0]; simp; positivity
          · rw [zero_add, D1 (by omega)]; simp; positivity
          · have h3 := (ih (l + 2) (by omega) (by omega) (by omega)).1
            simp only [show l + 2 - 1 = l + 1 by omega, show l + 2 - 2 = l by omega] at h3 ⊢
            calc |D (l + 2)| * W ≤ 4 ^ (l + 1) * k * W ^ l * W := by gcongr
              _ = 4 ^ (l + 1) * k * W ^ (l + 1) := by ring
              _ ≤ _ := by gcongr <;> first | exact hW1 | omega | norm_num
        have hgeo : ∀ m : ℕ, ∑ l ∈ range m, (4 : ℝ) ^ (l - 1) ≤ 1 + (4 : ℝ) ^ m / 12 := by
          intro m
          induction m with
          | zero => norm_num
          | succ m im =>
            rw [sum_range_succ]
            rcases m with _ | m
            · norm_num
            · simp only [Nat.add_sub_cancel] at im ⊢
              rw [pow_succ (4 : ℝ) (m + 1), pow_succ (4 : ℝ) m] at *
              linarith
        set S₁ := ∑ l ∈ range j, A j l * D l with hS1
        set S₂ := ∑ l ∈ range (j + 1), c j l with hS2
        have s1 : |S₁| * W ≤ g * ((1 + 4 ^ j / 12) * k * W ^ n) := by
          have : |S₁| * W ≤ ∑ l ∈ range j, g * (4 ^ (l - 1) * k * W ^ n) := by
            refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by linarith)).trans ?_
            rw [sum_mul]
            refine sum_le_sum fun l hl => ?_
            have hl' := mem_range.1 hl
            rw [abs_mul, mul_assoc]
            exact mul_le_mul (hA j hjN l hl'.le) (hbl l hl') (by positivity) hg
          refine this.trans ?_
          rw [← mul_sum, ← sum_mul, ← sum_mul]
          have := hgeo j
          gcongr
        have s2 : |S₂| ≤ (j + 1) * k := by
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l hl => hc j hjN l
            (Nat.lt_succ_iff.1 (mem_range.1 hl))).trans ?_)
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl
        have hstep : D (j + 1) = D j - A j j * D j - S₁ - S₂ := by
          rw [hrec j hjN, sum_add_distrib, sum_range_succ (fun l => A j l * D l)]; ring
        have hAj := hA j hjN j le_rfl
        have hAj0 := hdiag j hjN
        rw [abs_of_nonneg hAj0] at hAj
        have hWn : 0 < W ^ n := by positivity
        have hp : (j : ℝ) + 1 ≤ 4 ^ (n + 1) := by
          have : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) + 1 ≤ 4 ^ (n + 1) := by
            intro n
            induction n with
            | zero => norm_num
            | succ n im => rw [pow_succ]; push_cast at im ⊢; linarith
          exact this n
        have h4 : (4 : ℝ) ^ j = 4 * 4 ^ (n + 1) := by rw [hj, pow_succ]; ring
        have h41 : (4 : ℝ) ≤ 4 ^ (n + 1) := by
          rw [pow_succ]; have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num); linarith
        set P := (4 : ℝ) ^ (n + 1) with hP
        set Kn := k * W ^ n with hKn
        have hKn0 : 0 ≤ Kn := by positivity
        have hkKn : k ≤ Kn := le_mul_of_one_le_right hk (one_le_pow₀ hW1)
        rw [show n + 1 + 2 = j + 1 from rfl, show j + 1 - 1 = j from rfl, show j + 1 - 2 = n + 1 from rfl]
        have tgt : (4 : ℝ) ^ j * k * W ^ (n + 1) = 4 * P * Kn * W := by
          rw [h4, hKn, pow_succ]; ring
        rw [tgt]
        have b1' : |D j| ≤ P * Kn := by rw [hKn]; linarith
        have hr' : |r| * W ≤ P * Kn := by rw [hKn]; linarith
        have s1' : |S₁| * W ≤ g * ((1 + P / 3) * Kn) := by
          rw [h4] at s1; rw [hKn]; refine s1.trans (le_of_eq ?_); ring
        have s2' : |S₂| ≤ P * Kn :=
          s2.trans (mul_le_mul hp hkKn hk (by positivity))
        have hPK : 0 ≤ P * Kn := by positivity
        have hsm : (1 + P / 3) * Kn ≤ P * Kn := mul_le_mul_of_nonneg_right (by linarith) hKn0
        have s1'' : |S₁| * W ≤ g * (P * Kn) := s1'.trans (mul_le_mul_of_nonneg_left hsm hg)
        have s3 : |S₁| ≤ g * (P * Kn) := by
          refine le_trans ?_ s1''
          exact le_mul_of_one_le_right (abs_nonneg _) hW1
        refine ⟨?_, A j j * a, D j - A j j * r - S₁ - S₂, by positivity, ?_, ?_⟩
        · rw [hstep]
          have q1 : |A j j * D j| ≤ g * (P * Kn) := by
            rw [abs_mul, abs_of_nonneg hAj0]; exact mul_le_mul hAj b1' (abs_nonneg _) hg
          have q2 : |D j - A j j * D j - S₁ - S₂| ≤ |D j| + |A j j * D j| + |S₁| + |S₂| := by
            refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
          have : 0 ≤ g * (P * Kn) := by positivity
          rw [hW]; linarith
        · rw [hstep, hDj]
          rw [show j + 1 + 1 = j + 2 from rfl, pow_succ (-1 : ℝ) (j + 1)]; ring
        · have q1 : |A j j * r| * W ≤ g * (P * Kn) := by
            rw [abs_mul, abs_of_nonneg hAj0, mul_assoc]
            exact mul_le_mul hAj hr' (by positivity) hg
          have q2 : |D j - A j j * r - S₁ - S₂| ≤ |D j| + |A j j * r| + |S₁| + |S₂| := by
            refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
          have q3 := mul_le_mul_of_nonneg_right q2 (show 0 ≤ W by linarith)
          have q4 := mul_le_mul_of_nonneg_right b1' (show 0 ≤ W by linarith)
          have q5 := mul_le_mul_of_nonneg_right s2' (show 0 ≤ W by linarith)
          have : 0 ≤ P * Kn := hPK
          rw [hW] at *
          nlinarith
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · have : N = 1 := by obtain ⟨m, hm⟩ := hN; omega
    subst this
    rw [D1 one_pos] at hDN; norm_num at hDN
  · obtain ⟨-, a, r, ha, hr1, hr2⟩ := key N hge le_rfl
    have h3 : 3 ≤ N := by obtain ⟨m, hm⟩ := hN; omega
    have hs : ((-1 : ℝ)) ^ (N + 1) = 1 := (hN.add_one).neg_one_pow
    rw [hs, one_mul, hDN] at hr1
    have hr3 : 1 ≤ |r| := by rw [show r = -(1 + a) by linarith, abs_neg]; exact (le_abs_self _).trans' (by linarith)
    have e1 : (4 : ℝ) ^ (N - 1) * k * W ^ (N - 2) = 4 ^ (N - 1) * k * W ^ (N - 3) * W := by
      rw [show N - 2 = N - 3 + 1 by omega, pow_succ]; ring
    rw [e1] at hr2
    have := le_of_mul_le_mul_right hr2 (by linarith)
    linarith

end OR02
