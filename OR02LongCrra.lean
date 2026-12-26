import OR02Long
import OR02Noise

/-!
# O-R02, long-term debt: the CRRA case, and a check that the assumptions can be met

Every economy of the infinite-horizon model in which consumption stays positive has, for every CRRA
coefficient `γ ≥ 0`, a number `ℓ > 0` such that a cost shock whose distribution function has slope at
most `ℓ` leaves exactly one Markov equilibrium.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S] [Nonempty ι]

/-- On consumption levels above `a > 0` the slope of CRRA utility is at most `a ^ (-γ)`. -/
lemma crra_slope {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) {c c' : ℝ} (hc : a ≤ c) (hc' : a ≤ c') :
    |crra γ c - crra γ c'| ≤ a ^ (-γ) * |c - c'| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := crra γ) (f' := fun c => c ^ (-γ))
    (s := Set.Ici a) (C := a ^ (-γ)) (fun x hx => (hasDerivAt_crra (ha.trans_le hx)).hasDerivWithinAt)
    (fun x hx => by
      have hx0 : 0 < x := ha.trans_le hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
      exact Real.rpow_le_rpow_of_nonpos ha hx (neg_nonpos.2 hγ)) (convex_Ici a) hc' hc
  simpa only [Real.norm_eq_abs] using h

/-- **Existence and uniqueness for every economy with positive consumption and every CRRA
coefficient**, once the cost of default is random enough. -/
theorem long_debt_crra (R : Repeated ι X S) (h : S → ℝ) {η : ℝ} (z : ι) {κ T N a γ : ℝ} (hκ : 0 < κ)
    (hl0 : 0 ≤ 1 - R.lam) (hl1 : 1 - R.lam ≤ 1) (hN : N * (1 - (1 - R.lam) * R.δ) = 1) (hN1 : 1 ≤ N)
    (hd : ∀ j, 0 ≤ R.debt j ∧ R.debt j ≤ T) (hT : 0 < T) (hβ : 0 ≤ R.β) (hβ1 : R.β < 1) (hδ1 : R.δ ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (ha : 0 < a) (hy : ∀ s x, a ≤ R.y s - R.g s x - (1 + N) * T) (hγ : 0 ≤ γ) :
    ∃ ℓ > 0, ∀ ζ : Measure ℝ, IsProbabilityMeasure ζ → Integrable (fun t : ℝ => t) ζ →
      (∀ a b : ℝ, a ≤ b → ζ.real (Set.Ioc a b) ≤ ℓ * (b - a)) →
      ∃! e : (S → ι → ℝ) × (S → ℝ) × (S → ι → ℝ) × (S → ι → ι → ℝ) × (S → ι → X → ι → ℝ),
        R.RandomCostLong h η z ζ κ (crra γ) e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  have hm : 0 < a ^ (-γ) := Real.rpow_pos_of_pos ha _
  have hδ := R.δ_pos
  have hN0 : 0 < N := one_pos.trans_le hN1
  have h1β : 0 < 1 - R.β := by linarith
  set m := a ^ (-γ) with hmd
  refine ⟨(1 - R.β) / (8 * (R.δ * (m * T)) * N ^ 4 * (3 * (κ * (m * T)) + 4)), by positivity, fun ζ hζ hi hc => ?_⟩
  refine long_debt_unique (T := T) (N := N) (m := m)
    (ℓ := (1 - R.β) / (8 * (R.δ * (m * T)) * N ^ 4 * (3 * (κ * (m * T)) + 4)))
    ⟨hl0, hl1, hN, hN1, hd, hT, hm, fun s x c hc c' hc' => crra_slope ha hγ ((hy s x).trans hc.1) ((hy s x).trans hc'.1),
      hβ, hβ1, hδ1, h0, h1, hi, by positivity, hc⟩ hκ (le_of_eq ?_)
  field_simp

/-! ### The assumptions can be met -/

/-- An economy with two debt levels, half of the debt maturing every period, two spending levels and
two public states. -/
noncomputable def sample : Repeated (Fin 2) (Fin 2) (Fin 2) where
  debt := ![0, 1]
  debt_mono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  lam := 1 / 2
  y := ![6, 7]
  g := fun _ => ![0, 1]
  μ := fun _ _ => 1 / 2
  μ_pos := fun _ _ => by norm_num
  μ_sum := fun _ => by rw [Fin.sum_univ_two]; norm_num
  β := 9 / 10
  δ := 1
  δ_pos := one_pos
  pr := fun _ _ => 1 / 2
  pr_nonneg := fun _ _ => by norm_num
  pr_sum := fun _ => by rw [Fin.sum_univ_two]; norm_num

/-- For log utility (`γ = 1`) and any scale of the taste shocks there is a law of the cost shock with
which `sample` has exactly one Markov equilibrium. So the assumptions of `long_debt_unique` are not
contradictory. -/
theorem sample_unique {κ : ℝ} (hκ : 0 < κ) : ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧
    ∃! e : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → Fin 2 → ℝ)
        × (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ),
      sample.RandomCostLong (fun _ => 1) (1 / 4) 0 ζ κ (crra 1) e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  obtain ⟨ℓ, hℓ, H⟩ := long_debt_crra sample (fun _ => 1) (η := 1 / 4) 0 (κ := κ) (T := 1) (N := 2) (a := 1) (γ := 1) hκ
    (by simp only [sample]; norm_num) (by simp only [sample]; norm_num) (by simp only [sample]; norm_num) (by norm_num)
    (fun j => by fin_cases j <;> simp [sample]) one_pos (by simp only [sample]; norm_num)
    (by simp only [sample]; norm_num) le_rfl (by norm_num) (by norm_num) one_pos
    (fun s x => by fin_cases s <;> fin_cases x <;> simp [sample] <;> norm_num) zero_le_one
  obtain ⟨ζ, h1, h2, h3⟩ := exists_flat_law hℓ
  exact ⟨ζ, h1, H ζ h1 h2 h3⟩

/-- No randomness at all is the extreme case of a small cost shock in `default_noise`. -/
theorem dirac_small {ρ : ℝ} (hρ : 0 < ρ) : (∀ᵐ t ∂(Measure.dirac (0 : ℝ)), |t| < ρ) ∧
    ∫ t, t ∂(Measure.dirac (0 : ℝ)) = 0 := by
  constructor
  · rw [ae_dirac_eq]; simpa using hρ
  · simp

end OR02
