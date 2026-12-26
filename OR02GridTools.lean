import OR02Dynamic
import OR02GumbelMean
import OR02Odd

/-!
# O-R02, tools for the infinite-horizon model on an arbitrary finite grid

The expected maximum over finitely many alternatives, and one step of the joint map of values and
bids. The step is a contraction when the probability of a default next period is small.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

section emaxN

variable {ι : Type*} [Fintype ι] [Nonempty ι] {M : Measure (ι → ℝ)}

/-- Expected value of the best alternative. -/
noncomputable def emaxN (M : Measure (ι → ℝ)) (v : ι → ℝ) : ℝ :=
  ∫ ε, univ.sup' univ_nonempty (fun j => v j + ε j) ∂M

lemma best_ge (v ε : ι → ℝ) (j : ι) : v j + ε j ≤ univ.sup' univ_nonempty (fun j => v j + ε j) :=
  le_sup' (fun j => v j + ε j) (mem_univ j)

variable [IsProbabilityMeasure M] (hM : ∀ j, Integrable (fun ε : ι → ℝ => ε j) M)

include hM

lemma emaxN_integrable (v : ι → ℝ) :
    Integrable (fun ε : ι → ℝ => univ.sup' univ_nonempty (fun j => v j + ε j)) M := by
  have h1 : Integrable (fun ε : ι → ℝ => ∑ j, |v j + ε j|) M :=
    integrable_finsetSum _ fun j _ => ((integrable_const (v j)).add (hM j)).abs
  refine h1.mono' ?_ (Eventually.of_forall fun ε => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have h := Finset.measurable_sup' (univ_nonempty (α := ι)) (f := fun (j : ι) (ε : ι → ℝ) => v j + ε j)
      fun j _ => by fun_prop
    convert h using 1
    funext ε
    exact (Finset.sup'_apply univ_nonempty (fun (j : ι) (ε : ι → ℝ) => v j + ε j) ε).symm
  · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) fun j => v j + ε j
    rw [hj, Real.norm_eq_abs]
    exact single_le_sum (f := fun j => |v j + ε j|) (fun _ _ => abs_nonneg _) (mem_univ j)

lemma emaxN_mono {v v' : ι → ℝ} (h : ∀ j, v j ≤ v' j) : emaxN M v ≤ emaxN M v' :=
  integral_mono (emaxN_integrable hM v) (emaxN_integrable hM v') fun ε =>
    sup'_le _ _ fun j _ => (add_le_add (h j) le_rfl).trans (best_ge v' ε j)

lemma emaxN_add (v : ι → ℝ) (c : ℝ) : emaxN M (fun j => v j + c) = emaxN M v + c := by
  have : ∀ ε : ι → ℝ, univ.sup' univ_nonempty (fun j => v j + c + ε j)
      = univ.sup' univ_nonempty (fun j => v j + ε j) + c := fun ε => by
    refine le_antisymm (sup'_le _ _ fun j _ => ?_) ?_
    · have := best_ge v ε j; linarith
    · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) fun j => v j + ε j
      rw [hj]
      have := best_ge (fun j => v j + c) ε j
      linarith
  have h1 : emaxN M (fun j => v j + c)
      = ∫ ε, (univ.sup' univ_nonempty (fun j => v j + ε j) + c) ∂M :=
    integral_congr_ae (Eventually.of_forall this)
  rw [h1, integral_add (emaxN_integrable hM v) (integrable_const _)]; simp [emaxN]

lemma emaxN_close {v v' : ι → ℝ} {e : ℝ} (h : ∀ j, |v j - v' j| ≤ e) :
    |emaxN M v - emaxN M v'| ≤ e := by
  have m1 := emaxN_mono hM (v := v) (v' := fun j => v' j + e) fun j => by linarith [(abs_le.1 (h j)).2]
  have m2 := emaxN_mono hM (v := v') (v' := fun j => v j + e) fun j => by linarith [(abs_le.1 (h j)).1]
  rw [emaxN_add hM] at m1 m2
  rw [abs_le]; constructor <;> linarith

/-- An alternative that is chosen with positive probability matters. -/
lemma emaxN_strict {v v' : ι → ℝ} (h : ∀ j, v' j ≤ v j) {k : ι} (hk : v' k < v k)
    (hpos : 0 < choiceLaw M v' k) : emaxN M v' < emaxN M v := by
  set A : Set (ι → ℝ) := {ε | ∀ i, v' i + ε i ≤ v' k + ε k} with hA
  have hAm : MeasurableSet A := measurableSet_best _ _
  have hp : 0 < M.real A := hpos
  have h1 : emaxN M v' + (v k - v' k) * M.real A ≤ emaxN M v := by
    have e : (v k - v' k) * M.real A = ∫ ε, A.indicator (fun _ => v k - v' k) ε ∂M := by
      rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [e]
    unfold emaxN
    rw [← integral_add (emaxN_integrable hM _) ((integrable_const _).indicator hAm)]
    refine integral_mono ((emaxN_integrable hM _).add ((integrable_const _).indicator hAm))
      (emaxN_integrable hM _) fun ε => ?_
    simp only
    by_cases hε : ε ∈ A
    · rw [Set.indicator_of_mem hε]
      have h2 : univ.sup' univ_nonempty (fun j => v' j + ε j) ≤ v' k + ε k := sup'_le _ _ fun j _ => hε j
      have := best_ge v ε k
      linarith
    · rw [Set.indicator_of_notMem hε, add_zero]
      exact sup'_le _ _ fun j _ => (add_le_add (h j) le_rfl).trans (best_ge v ε j)
  have := mul_pos (sub_pos.2 hk) hp
  linarith

end emaxN

/-! ### One step of the joint map of values and bids -/

section step

variable {n : ℕ}

/-- Revenue at bids cut to `[0, 1]`; `gi` are the increments. -/
noncomputable def rv (gi P : Fin (n + 2) → ℝ) (j : Fin (n + 2)) : ℝ :=
  ∑ k, if k ≤ j then max 0 (min 1 (P k)) * gi k else 0

lemma rv_mem {gi B : Fin (n + 2) → ℝ} (h0 : ∀ k, 0 ≤ gi k) (hs : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j)
    (P : Fin (n + 2) → ℝ) (j : Fin (n + 2)) : 0 ≤ rv gi P j ∧ rv gi P j ≤ B j := by
  unfold rv
  have hc : ∀ x : ℝ, 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  constructor
  · exact sum_nonneg fun k _ => by split_ifs; exacts [mul_nonneg (hc _).1 (h0 k), le_rfl]
  · rw [← hs j]
    exact sum_le_sum fun k _ => by
      split_ifs
      exacts [mul_le_of_le_one_left (h0 k) (hc _).2, le_rfl]

lemma clip_close (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  rw [max_comm 0, max_comm 0, min_comm 1 x, min_comm 1 y]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max x 1 y 1).trans ?_)
  simp

lemma rv_close {gi B : Fin (n + 2) → ℝ} (h0 : ∀ k, 0 ≤ gi k)
    (hs : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j) {P P' : Fin (n + 2) → ℝ} {w : ℝ}
    (hP : ∀ k, |P k - P' k| ≤ w) (j : Fin (n + 2)) : |rv gi P j - rv gi P' j| ≤ w * B j := by
  unfold rv
  rw [← sum_sub_distrib, ← hs j, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  split_ifs
  · rw [← sub_mul, abs_mul, abs_of_nonneg (h0 k)]
    exact mul_le_mul_of_nonneg_right ((clip_close _ _).trans (hP k)) (h0 k)
  · simp

/-- Value of choosing debt `j` with debt `i` due, for values `r` of repaying, `a` of default, the
default rule `d`, a probability `p` of the second state and bids `P`. -/
noncomputable def fv (B gi : Fin (n + 2) → ℝ) (β y p : ℝ) (d : Fin 2 → Fin (n + 2) → Bool) (u : ℝ → ℝ)
    (a : Fin 2 → ℝ) (r P : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) : ℝ :=
  u (y - B i + rv gi P j) + β * ((1 - p) * Repeated.cont (fun _ => r) a d 0 j
    + p * Repeated.cont (fun _ => r) a d 1 j)

variable {B gi : Fin (n + 2) → ℝ} {β y p : ℝ} {d : Fin 2 → Fin (n + 2) → Bool} {u u' : ℝ → ℝ}
  {a a' : Fin 2 → ℝ} {r r' P P' : Fin (n + 2) → ℝ}

lemma fv_close (h0 : ∀ k, 0 ≤ gi k) (hs : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j) {T : ℝ}
    (hT : ∀ j, 0 ≤ B j ∧ B j ≤ T) (hy : y = 1 + T) (hβ : 0 ≤ β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : ∀ c ∈ Set.Icc 1 (1 + 2 * T), ∀ c' ∈ Set.Icc 1 (1 + 2 * T), |u c - u c'| ≤ 2 * |c - c'|)
    {e w D : ℝ} (hw : 0 ≤ w) (hue : ∀ c ∈ Set.Icc 1 (1 + 2 * T), |u c - u' c| ≤ e)
    (hr : ∀ i, |r i - r' i| ≤ D) (ha : ∀ s, |a s - a' s| ≤ D) (hP : ∀ k, |P k - P' k| ≤ w)
    (i j : Fin (n + 2)) :
    |fv B gi β y p d u a r P i j - fv B gi β y p d u' a' r' P' i j| ≤ 2 * (w * T) + e + β * D := by
  have hin : ∀ P : Fin (n + 2) → ℝ, y - B i + rv gi P j ∈ Set.Icc 1 (1 + 2 * T) := fun P => by
    have h1 := rv_mem h0 hs P j
    have h2 := hT i; have h3 := hT j
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hc : ∀ s, |Repeated.cont (fun _ => r) a d s j - Repeated.cont (fun _ => r') a' d s j| ≤ D := fun s => by
    unfold Repeated.cont; split_ifs; exacts [hr j, ha s]
  have k0 := abs_le.1 (hc 0)
  have k1 := abs_le.1 (hc 1)
  have h1 := hu _ (hin P) _ (hin P')
  have h2 : |y - B i + rv gi P j - (y - B i + rv gi P' j)| ≤ w * T := by
    rw [add_sub_add_left_eq_sub]
    exact (rv_close h0 hs hP j).trans (mul_le_mul_of_nonneg_left (hT j).2 hw)
  have h3 := abs_le.1 (hue _ (hin P'))
  have h4 := abs_le.1 (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
  have hp1' : 0 ≤ 1 - p := by linarith
  have m1 : (1 - p) * (Repeated.cont (fun _ => r) a d 0 j - Repeated.cont (fun _ => r') a' d 0 j)
      + p * (Repeated.cont (fun _ => r) a d 1 j - Repeated.cont (fun _ => r') a' d 1 j) ≤ D := by
    nlinarith [mul_le_mul_of_nonneg_left k0.2 hp1', mul_le_mul_of_nonneg_left k1.2 hp0]
  have m2 : -D ≤ (1 - p) * (Repeated.cont (fun _ => r) a d 0 j - Repeated.cont (fun _ => r') a' d 0 j)
      + p * (Repeated.cont (fun _ => r) a d 1 j - Repeated.cont (fun _ => r') a' d 1 j) := by
    nlinarith [mul_le_mul_of_nonneg_left k0.1 hp1', mul_le_mul_of_nonneg_left k1.1 hp0]
  have m1' := mul_le_mul_of_nonneg_left m1 hβ
  have m2' := mul_le_mul_of_nonneg_left m2 hβ
  unfold fv
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The weighted average of bond values reacts little when the values are close and the range of the
bond values is small. -/
lemma avg_close {s : Finset (Fin (n + 2))} (hs : s.Nonempty) {κ w D : ℝ} (hκ : 0 ≤ κ)
    (q f f' : Fin (n + 2) → ℝ) (hq : ∀ i j, q i - q j ≤ D) (hf : ∀ j, |f j - f' j| ≤ w) :
    |avg s (fun j => Real.exp (κ * f j)) q - avg s (fun j => Real.exp (κ * f' j)) q| ≤ D * (2 * κ * w) / 4 := by
  have h := avg_lip hs (fun j => Real.exp (κ * f' j)) q (fun j => κ * (f j - f' j))
    (fun _ _ => Real.exp_pos _) (D := D) (W := 2 * κ * w) (fun i _ j _ => hq i j) (fun i _ j _ => by
      have h1 := (abs_le.1 (hf i)).2; have h2 := (abs_le.1 (hf j)).1
      have := mul_le_mul_of_nonneg_left (show f i - f' i - (f j - f' j) ≤ 2 * w by linarith) hκ
      linarith)
  have e : (fun j => Real.exp (κ * f' j) * Real.exp (κ * (f j - f' j))) = fun j => Real.exp (κ * f j) := by
    funext j; rw [← Real.exp_add]; congr 1; ring
  rwa [e] at h

/-- The joint map of values and scaled bids. -/
noncomputable def TT (B gi : Fin (n + 2) → ℝ) (β y p κ K : ℝ) (d : Fin 2 → Fin (n + 2) → Bool)
    (M : Measure (Fin (n + 2) → ℝ)) (q : Fin (n + 2) → ℝ) (u : ℝ → ℝ) (a : Fin 2 → ℝ)
    (z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)) :
    (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ) :=
  (fun i => emaxN M (fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i),
    fun i k => K * avg (univ.filter (k ≤ ·))
      (fun j => Real.exp (κ * fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i j)) q)

lemma TT_fst (B gi : Fin (n + 2) → ℝ) (β y p κ K : ℝ) (d : Fin 2 → Fin (n + 2) → Bool)
    (M : Measure (Fin (n + 2) → ℝ)) (q : Fin (n + 2) → ℝ) (u : ℝ → ℝ) (a : Fin 2 → ℝ)
    (z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)) (i : Fin (n + 2)) :
    (TT B gi β y p κ K d M q u a z).1 i
      = emaxN M (fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i) := rfl

lemma TT_snd (B gi : Fin (n + 2) → ℝ) (β y p κ K : ℝ) (d : Fin 2 → Fin (n + 2) → Bool)
    (M : Measure (Fin (n + 2) → ℝ)) (q : Fin (n + 2) → ℝ) (u : ℝ → ℝ) (a : Fin 2 → ℝ)
    (z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)) (i k : Fin (n + 2)) :
    (TT B gi β y p κ K d M q u a z).2 i k = K * avg (univ.filter (k ≤ ·))
      (fun j => Real.exp (κ * fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i j)) q := rfl

lemma TT_close {M : Measure (Fin (n + 2) → ℝ)} [IsProbabilityMeasure M]
    (hM : ∀ j, Integrable (fun ε : Fin (n + 2) → ℝ => ε j) M)
    (h0 : ∀ k, 0 ≤ gi k) (hs : ∀ j, ∑ k, (if k ≤ j then gi k else 0) = B j) {T κ K R : ℝ} (hT0 : 0 < T)
    (hT : ∀ j, 0 ≤ B j ∧ B j ≤ T) (hy : y = 1 + T) (hβ : 0 ≤ β) (hβ1 : β < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hκ : 0 ≤ κ) (hK : K = 4 * T / (1 - β)) {q : Fin (n + 2) → ℝ} (hq : ∀ i j, q i - q j ≤ R)
    (hR : K * R * κ ≤ 2)
    (hu : ∀ c ∈ Set.Icc 1 (1 + 2 * T), ∀ c' ∈ Set.Icc 1 (1 + 2 * T), |u c - u c'| ≤ 2 * |c - c'|)
    {e : ℝ} (he : 0 ≤ e) (hue : ∀ c ∈ Set.Icc 1 (1 + 2 * T), |u c - u' c| ≤ e)
    (z z' : (Fin (n + 2) → ℝ) × (Fin (n + 2) → Fin (n + 2) → ℝ)) {D : ℝ} (hD : dist z z' ≤ D)
    (ha : ∀ s, |a s - a' s| ≤ D) :
    dist (TT B gi β y p κ K d M q u a z) (TT B gi β y p κ K d M q u' a' z') ≤ (1 + β) / 2 * D + e := by
  have h1β : 0 < 1 - β := by linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hD0 : 0 ≤ D := dist_nonneg.trans hD
  have hb0 : 0 ≤ (1 + β) / 2 * D + e := by positivity
  have hr : ∀ i, |z.1 i - z'.1 i| ≤ D := fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist z.1 z'.1 i).trans ((le_max_left _ _).trans hD)
  have hP : ∀ i k, |z.2 i k / K - z'.2 i k / K| ≤ D / K := fun i k => by
    rw [← sub_div, abs_div, abs_of_pos hK0]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (z.2 i) (z'.2 i) k).trans
      ((dist_le_pi_dist z.2 z'.2 i).trans ((le_max_right _ _).trans hD))
  have hf : ∀ i j, |fv B gi β y p d u a z.1 (fun k => z.2 i k / K) i j
      - fv B gi β y p d u' a' z'.1 (fun k => z'.2 i k / K) i j| ≤ (1 + β) / 2 * D + e := fun i j => by
    refine (fv_close h0 hs hT hy hβ hp0 hp1 hu (div_nonneg hD0 hK0.le) hue hr ha (hP i) i j).trans
      (le_of_eq ?_)
    rw [hK]; field_simp; ring
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff hb0).2 fun i => ?_) ((dist_pi_le_iff hb0).2 fun i =>
    (dist_pi_le_iff hb0).2 fun k => ?_)
  · rw [Real.dist_eq]; exact emaxN_close hM (hf i)
  · rw [Real.dist_eq]
    show |K * _ - K * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hK0]
    have h1 := avg_close (s := univ.filter (k ≤ ·)) ⟨k, by simp⟩ hκ q _ _ hq (hf i)
    have h2 := mul_le_mul_of_nonneg_left h1 hK0.le
    refine h2.trans ?_
    calc K * (R * (2 * κ * ((1 + β) / 2 * D + e)) / 4)
        = (K * R * κ) / 2 * ((1 + β) / 2 * D + e) := by ring
      _ ≤ 2 / 2 * ((1 + β) / 2 * D + e) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR zero_le_two) hb0
      _ = _ := by ring

end step

end OR02
