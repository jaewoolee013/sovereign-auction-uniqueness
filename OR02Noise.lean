import OR02GridThm
import OR02Smooth

/-!
# O-R02, how much randomness in the cost of default the infinite-horizon model needs

One economy on an arbitrary finite grid: with little randomness in the cost of default it has two
Markov equilibria, with enough randomness it has one. The taste shocks of the debt choice play no
role in this: their scale is arbitrary.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

section random

variable {n : ℕ} {B : Fin (n + 2) → ℝ} {β δ y p κ ρ : ℝ} {u : ℝ → ℝ} {h : Fin 2 → ℝ}
  {d : Fin 2 → Fin (n + 2) → Bool} {a : Fin 2 → ℝ} {r : Fin (n + 2) → ℝ} {P : Fin (n + 2) → Fin (n + 2) → ℝ}
  {ζ : Measure ℝ} [IsProbabilityMeasure ζ]

/-- With a gap `ρ` in every default decision, mean-zero cost shocks smaller than `ρ` change neither
decisions nor values. -/
lemma jointSol_values (H : JointSol B β δ y p κ u h d ρ a r P) (hζ : ∀ᵐ t ∂ζ, |t| < ρ) (h0 : ∫ t, t ∂ζ = 0) :
    (wv ζ (fun _ => r) a : Fin 2 → Fin (n + 2) → ℝ) = Repeated.cont (fun _ => r) a d ∧
      (rp ζ (fun _ => r) a : Fin 2 → Fin (n + 2) → ℝ) = gbond d := by
  have hint : Integrable (fun t : ℝ => t) ζ :=
    Integrable.of_bound (by fun_prop) ρ (hζ.mono fun t ht => by rw [Real.norm_eq_abs]; exact ht.le)
  constructor
  · funext s i
    unfold wv Repeated.cont
    by_cases hd : d s i = true
    · rw [ite_eq_left hd]
      have : ∫ t, max (r i) (a s + t) ∂ζ = ∫ _, r i ∂ζ := integral_congr_ae (hζ.mono fun t ht =>
        max_eq_left (by linarith [(H.gap s i).1 hd, (abs_lt.1 ht).2]))
      rw [this]; simp
    · rw [ite_eq_right hd]
      have hd' : d s i = false := by simpa using hd
      have : ∫ t, max (r i) (a s + t) ∂ζ = ∫ t, (a s + t) ∂ζ := integral_congr_ae (hζ.mono fun t ht =>
        max_eq_right (by linarith [(H.gap s i).2 hd', (abs_lt.1 ht).1]))
      rw [this, integral_add (integrable_const _) hint, h0]; simp
  · funext s i
    unfold rp gbond
    by_cases hd : d s i = true
    · rw [ite_eq_left hd]
      have : {t : ℝ | a s + t ≤ r i} =ᵐ[ζ] Set.univ := hζ.mono fun t ht => by
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        show a s + t ≤ r i
        linarith [(H.gap s i).1 hd, (abs_lt.1 ht).2]
      rw [measureReal_congr this]; simp
    · rw [ite_eq_right hd]
      have hd' : d s i = false := by simpa using hd
      have : {t : ℝ | a s + t ≤ r i} =ᵐ[ζ] (∅ : Set ℝ) := hζ.mono fun t ht => by
        refine ⟨fun h1 => ?_, fun h1 => absurd h1 (Set.notMem_empty t)⟩
        have h2 : a s + t ≤ r i := h1
        linarith [(H.gap s i).2 hd', (abs_lt.1 ht).1]
      rw [measureReal_congr this]; simp

/-- A solution of the joint equations is a Markov equilibrium of the model with small cost shocks. -/
lemma jointSol_random (hB : StrictMono B) (hB0 : B 0 = 0) (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (H : JointSol B β δ y p κ u h d ρ a r P) (hζ : ∀ᵐ t ∂ζ, |t| < ρ) (h0 : ∫ t, t ∂ζ = 0) :
    ∃ π, (grid B hB β δ y p hδ hp0 hp1).RandomCost h 0 0 ζ κ u (fun _ => r) a (fun _ => P) π := by
  obtain ⟨e1, e2⟩ := jointSol_values H hζ h0
  set E := fun s i => (grid B hB β δ y p hδ hp0 hp1).stage (Repeated.cont (fun _ => r) a d) (gbond d) s i with hE
  have hval : ∀ s i x j, (E s i).val u (P i) x j = fv B (ginc B) β y p d u a r (P i) i j := fun s i x j => by
    unfold Economy.val fv
    have h1 : (E s i).cons (P i) x j = y - B i + rv (ginc B) (P i) j := by
      have h2 : (E s i).cons (P i) x j = y - 0 - B i + (E s i).revenue (P i) j := rfl
      rw [h2, hE, grid_revenue hB hδ hp0 hp1 hB0, sub_zero]
      unfold rv
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [min_eq_right (H.bids i k).2, max_eq_right (H.bids i k).1]
    rw [h1, hE, grid_EV]; rfl
  refine ⟨fun s i x j => logit κ ((E s i).val u (P i) x) j, ?_⟩
  refine ⟨fun s i => ?_, fun s i => ?_, fun s => ?_⟩
  · rw [e1, e2]
    refine ((E s i).isEquilibrium_iff (logit_pos κ) u _ _).2 ⟨?_, rfl⟩
    funext k
    have hacc : (E s i).accept k = univ.filter (k ≤ ·) := grid_accept hB hδ hp0 hp1 hB0 s i k
    have hEQ : ∀ j, (E s i).EQ j = (1 - p) * gbond d 0 j + p * gbond d 1 j := grid_EQ hB hδ hp0 hp1 s i
    rw [bidMap_known (fun _ _ => rfl) κ u (P i) () k, hacc]
    simp only [hval, hEQ]
    exact H.bid i k
  · rw [e1, e2, univ_unique, sum_singleton]
    show r i = 1 * emaxN _ ((E s i).val u (P i) default)
    rw [one_mul, H.val i]
    congr 1; funext j; exact (hval s i _ j).symm
  · rw [H.dft s]
    show _ = ∑ _x : Unit, (1 : ℝ) * u (y - 0) - h s + β * ∑ s', ![1 - p, p] s' * (0 * _ + (1 - 0) * a s')
    rw [Fin.sum_univ_two, univ_unique, sum_singleton, one_mul, sub_zero, sub_zero]
    simp only [zero_mul, zero_add, one_mul]; rfl

end random

/-- **Randomness in the cost of default decides.** On every finite grid of debt levels
`0 = B 0 < … < B (n + 1)`, for logit taste shocks of every scale, `0 < β < 1` and `0 < δ ≤ 1`, there
are an economy `R`, costs `h`, numbers `ρ, ℓ > 0` and `ε > 0` such that for every CRRA coefficient
`γ ∈ [0, ε)`:
* if the cost shock has mean zero and is smaller than `ρ`, the infinite-horizon model has two Markov
  equilibria, one without default and one with default at the largest debt level in state `1`;
* if the distribution function of the cost shock has slope at most `ℓ`, it has exactly one. -/
theorem default_noise {n : ℕ} {B : Fin (n + 2) → ℝ} (hB : StrictMono B) (hB0 : B 0 = 0)
    {κ β δ : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (R : Repeated (Fin (n + 2)) Unit (Fin 2)) (h : Fin 2 → ℝ) (ρ ℓ ε : ℝ), 0 < ρ ∧ 0 < ℓ ∧ 0 < ε ∧
      R.debt = B ∧ R.β = β ∧ R.δ = δ ∧ R.lam = 1 ∧
      (∀ s x b, 1 ≤ R.y s - R.g s x - R.debt b) ∧ ∀ γ, 0 ≤ γ → γ < ε →
        (∀ ζ : Measure ℝ, IsProbabilityMeasure ζ → (∀ᵐ t ∂ζ, |t| < ρ) → ∫ t, t ∂ζ = 0 →
          ∃ VR VR' VD VD' P P' π π', R.RandomCost h 0 0 ζ κ (crra γ) VR VD P π ∧
            R.RandomCost h 0 0 ζ κ (crra γ) VR' VD' P' π' ∧ P ≠ P' ∧
            (∀ s i, rp ζ VR VD s i = 1) ∧
            ∀ s i, rp ζ VR' VD' s i = if s = 1 ∧ i = Fin.last (n + 1) then 0 else 1) ∧
        ∀ ζ : Measure ℝ, IsProbabilityMeasure ζ → Integrable (fun t : ℝ => t) ζ →
          (∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a)) →
          ∃! e : (Fin 2 → Fin (n + 2) → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Fin (n + 2) → Fin (n + 2) → ℝ)
              × (Fin 2 → Fin (n + 2) → Unit → Fin (n + 2) → ℝ),
            R.RandomCost h 0 0 ζ κ (crra γ) e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  obtain ⟨h, p, ρ, hp0, hp1, hρ, -, ε, hε, H⟩ := grid_core hB hB0 hκ hβ hβ1 hδ hδ1
  set T := B (Fin.last (n + 1)) with hT
  have hT0 : 0 < T := by rw [hT, ← hB0]; exact hB Fin.last_pos
  have hr : ∀ j, 0 ≤ B j ∧ B j ≤ T := fun j =>
    ⟨by rw [← hB0]; exact hB.monotone (Fin.zero_le j), hB.monotone (Fin.le_last j)⟩
  have h1β : 0 < 1 - β := by linarith
  refine ⟨grid B hB β δ (1 + T) p hδ hp0.le hp1.le, h, ρ, (1 - β) / (4 * δ * (2 * T) * (κ * (2 * T) + 2)), ε, hρ,
    by positivity, hε, rfl, rfl, rfl, rfl,
    fun s x b => grid_cons hB hδ hp0.le hp1.le s x b, fun γ g0 g1 => ?_⟩
  obtain ⟨hl, a, r, r', P, P', S1, S2⟩ := H γ g0 g1
  refine ⟨fun ζ hζ hs h0 => ?_, fun ζ hζ hi hc => ?_⟩
  · obtain ⟨π, m1⟩ := jointSol_random hB hB0 hδ hp0.le hp1.le S1 hs h0
    obtain ⟨π', m2⟩ := jointSol_random hB hB0 hδ hp0.le hp1.le S2 hs h0
    refine ⟨_, _, _, _, _, _, π, π', m1, m2, fun hPP => ?_, fun s i => ?_, fun s i => ?_⟩
    · have h1 : P 0 (Fin.last (n + 1)) = P' 0 (Fin.last (n + 1)) :=
        congrFun (congrFun (congrFun hPP 0) 0) (Fin.last (n + 1))
      rw [S1.bid, S2.bid] at h1
      have hs : (univ.filter (Fin.last (n + 1) ≤ ·) : Finset (Fin (n + 2))) = {Fin.last (n + 1)} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hj => le_antisymm (Fin.le_last j) hj, fun hj => hj ▸ le_rfl⟩
      rw [hs] at h1; unfold avg at h1
      rw [sum_singleton, sum_singleton, sum_singleton, sum_singleton,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne', mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] at h1
      simp only [bond_nev, bond_top, ite_true] at h1
      have := mul_pos hδ hp0
      linarith
    · rw [(jointSol_values S1 hs h0).2]; simp [gbond, dnev]
    · rw [(jointSol_values S2 hs h0).2]
      unfold gbond
      by_cases hsi : s = 1 ∧ i = Fin.last (n + 1)
      · rw [(dtop_false s i).2 hsi, ite_eq_left hsi]; simp
      · have hd : dtop n s i = true := by rw [← Bool.not_eq_false, dtop_false]; exact hsi
        rw [hd, ite_eq_right hsi]; simp
  · refine random_cost_unique (T := T) (m := 2) (ℓ := (1 - β) / (4 * δ * (2 * T) * (κ * (2 * T) + 2)))
      ⟨rfl, hr, hT0, two_pos, fun s x c hc c' hc' => ?_, hβ.le, hβ1, hδ1, le_rfl, zero_le_one, hi,
        by positivity, hc⟩ hκ (le_of_eq ?_)
    · have e1 : (grid B hB β δ (1 + T) p hδ hp0.le hp1.le).y s
          - (grid B hB β δ (1 + T) p hδ hp0.le hp1.le).g s x = 1 + T := sub_zero _
      rw [e1] at hc hc'
      exact hl c ⟨by linarith [hc.1], by linarith [hc.2]⟩ c' ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    · show 4 * δ * _ * (2 * T) * (κ * (2 * T) + 2) = 1 - β
      field_simp

/-- Both cases of `default_noise` occur: there are laws of the cost shock of either kind. -/
theorem exists_flat_law {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧
    Integrable (fun t : ℝ => t) ζ ∧ ∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a) := by
  refine ⟨ENNReal.ofReal ℓ • volume.restrict (Set.Icc 0 (1 / ℓ)), ⟨?_⟩, ?_, fun a b hab => ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul hℓ.le, mul_one_div_cancel hℓ.ne', ENNReal.ofReal_one]
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (continuous_id.continuousOn (s := Set.Icc 0 (1 / ℓ))).integrableOn_Icc
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hℓ.le]
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    rw [← Real.volume_real_Ioc_of_le hab]
    exact ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (Measure.restrict_apply_le _ _)

end OR02
