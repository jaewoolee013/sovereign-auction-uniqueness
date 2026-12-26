import OR01Noise
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Real

/-!
# O-R01, preference shocks as random variables

`arum M` is the choice law of a government that maximises value plus an additive shock with law
`M`. Exchangeable shocks without ties and with full support, in particular independent and
identically distributed ones, satisfy `ExchangeableNoise`.
-/

open Finset MeasureTheory Filter Topology

namespace OR01

/-- Probability that debt level `j` maximises value plus shock. -/
noncomputable def arum (M : Measure (Fin 3 → ℝ)) : ChoiceLaw (Fin 3) :=
  fun v j => M.real {ε | ∀ i, v i + ε i ≤ v j + ε j}

lemma measurableSet_choice (v : Fin 3 → ℝ) (j : Fin 3) :
    MeasurableSet {ε : Fin 3 → ℝ | ∀ i, v i + ε i ≤ v j + ε j} := by
  have : {ε : Fin 3 → ℝ | ∀ i, v i + ε i ≤ v j + ε j} = ⋂ i, {ε | v i + ε i ≤ v j + ε j} := by
    ext; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)

theorem arum_exchangeable (M : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure M]
    [M.IsOpenPosMeasure] (hties : ∀ i j, i ≠ j → ∀ c : ℝ, M {ε | ε i - ε j = c} = 0)
    (hexch : ∀ τ : Equiv.Perm (Fin 3), MeasurePreserving (fun (ε : Fin 3 → ℝ) i => ε (τ i)) M M) :
    ExchangeableNoise (arum M) where
  pos := fun v j => by
    unfold arum
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    have hopen : IsOpen {ε : Fin 3 → ℝ | ∀ i, i ≠ j → v i + ε i < v j + ε j} := by
      have : {ε : Fin 3 → ℝ | ∀ i, i ≠ j → v i + ε i < v j + ε j}
          = ⋂ i, {ε | i ≠ j → v i + ε i < v j + ε j} := by ext; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => ?_
      by_cases h : i = j
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, true_implies]
        exact isOpen_lt (by fun_prop) (by fun_prop)
    have hne : {ε : Fin 3 → ℝ | ∀ i, i ≠ j → v i + ε i < v j + ε j}.Nonempty :=
      ⟨fun i => if i = j then -v i + 1 else -v i, fun i hi => by simp [hi]⟩
    refine (hopen.measure_pos M hne).trans_le (measure_mono fun ε hε i => ?_)
    by_cases h : i = j
    · rw [h]
    · exact (hε i h).le
  sum_one := fun v => by
    unfold arum
    have hd : ∀ i j, i ≠ j → M ({ε | ∀ k, v k + ε k ≤ v i + ε i} ∩ {ε | ∀ k, v k + ε k ≤ v j + ε j})
        = 0 := fun i j hij => by
      refine measure_mono_null (fun ε hε => ?_) (hties i j hij (v j - v i))
      have h1 := hε.1 j; have h2 := hε.2 i
      simp only [Set.mem_ofPred_eq]; linarith
    have hU : (⋃ j ∈ (univ : Finset (Fin 3)), {ε : Fin 3 → ℝ | ∀ k, v k + ε k ≤ v j + ε j})
        = Set.univ := by
      ext ε
      simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := Finite.exists_max fun k => v k + ε k
      exact ⟨j, hj⟩
    have := measureReal_biUnion_finset₀ (μ := M) (s := (univ : Finset (Fin 3)))
      (f := fun j => {ε : Fin 3 → ℝ | ∀ k, v k + ε k ≤ v j + ε j})
      (fun i _ j _ hij => hd i j hij) (fun j _ => (measurableSet_choice v j).nullMeasurableSet)
    rw [← this, hU]
    simp
  cont := fun j => by
    refine continuous_iff_continuousAt.2 fun v => ?_
    unfold arum
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := M) (𝓝 v)
      (measurableSet_choice v j) (fun w => measurableSet_choice w j) ?_
    · exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
    · have hnull : ∀ᵐ ε ∂M, ∀ i, i ≠ j → v i + ε i ≠ v j + ε j := by
        rw [ae_all_iff]
        intro i
        by_cases h : i = j
        · exact Eventually.of_forall fun _ hne => absurd h hne
        · have : M {ε | ε i - ε j = v j - v i} = 0 := hties i j h _
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ε hε _ heq
          exact hε (show ε i - ε j = v j - v i by linarith)
      filter_upwards [hnull] with ε hε
      have h1 : ∀ᶠ w : Fin 3 → ℝ in 𝓝 v, ∀ i, (w i + ε i ≤ w j + ε j ↔ v i + ε i ≤ v j + ε j) := by
        rw [eventually_all]
        intro i
        by_cases h : i = j
        · subst h; simp
        · have c1 : ContinuousAt (fun w : Fin 3 → ℝ => w i + ε i) v :=
            ((continuous_apply i).add continuous_const).continuousAt
          have c2 : ContinuousAt (fun w : Fin 3 → ℝ => w j + ε j) v :=
            ((continuous_apply j).add continuous_const).continuousAt
          rcases lt_or_gt_of_ne (hε i h) with hlt | hgt
          · filter_upwards [c1.eventually_lt c2 hlt] with w hw
            exact ⟨fun _ => hlt.le, fun _ => hw.le⟩
          · filter_upwards [c2.eventually_lt c1 hgt] with w hw
            exact ⟨fun h => absurd h (not_le.2 hw), fun h => absurd h (not_le.2 hgt)⟩
      filter_upwards [h1] with w hw
      exact forall_congr' hw
  shift := fun v c j => by
    unfold arum
    congr 1
    ext ε
    simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  exch := fun τ v j => by
    unfold arum
    have hpre := (hexch τ).measureReal_preimage
      (measurableSet_choice (fun i => v (τ i)) j).nullMeasurableSet
    rw [← hpre]
    congr 1
    ext ε
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h i => by simpa using h (τ.symm i), fun h i => h (τ i)⟩
  mono := fun v v' j hj hne => by
    unfold arum
    refine measureReal_mono (fun ε hε i => ?_)
    by_cases h : i = j
    · rw [h]
    · have := hε i
      rw [hne i h] at this
      linarith

/-- Independent and identically distributed shocks. -/
noncomputable def iid (ν : Measure ℝ) : Measure (Fin 3 → ℝ) := Measure.pi fun _ => ν

theorem iid_exchangeable (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] : ExchangeableNoise (arum (iid ν)) := by
  have : IsProbabilityMeasure (iid ν) := by unfold iid; infer_instance
  have : (iid ν).IsOpenPosMeasure := by unfold iid; infer_instance
  refine arum_exchangeable (iid ν) ?_ ?_
  · intro i j hij c
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) i
    have hms : MeasurableSet {z : ℝ × (Fin 2 → ℝ) | z.1 - z.2 k = c} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hset : {ε : Fin 3 → ℝ | ε i - ε (i.succAbove k) = c}
        = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹'
          {z : ℝ × (Fin 2 → ℝ) | z.1 - z.2 k = c} := by
      ext ε; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
    unfold iid
    rw [hset, hmp.measure_preimage hms.nullMeasurableSet, Measure.measure_prod_null hms]
    refine Eventually.of_forall fun t => ?_
    have : Prod.mk t ⁻¹' {z : ℝ × (Fin 2 → ℝ) | z.1 - z.2 k = c} = {g | g k = t - c} := by
      ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    simp only [this, Pi.zero_apply]
    exact Measure.pi_hyperplane (fun _ : Fin 2 => ν) k (t - c)
  · intro τ
    have h := measurePreserving_piCongrLeft (α := fun _ : Fin 3 => ℝ) (fun _ => ν) τ.symm
    have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) τ.symm : (Fin 3 → ℝ) → Fin 3 → ℝ)
        = fun ε i => ε (τ i) := by
      funext ε i
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) τ.symm ε (τ i)
      rw [Equiv.symm_apply_apply] at this
      exact this
    rw [he] at h
    exact h

/-- **Independent and identically distributed shocks.** Let the shocks to the three debt levels be
i.i.d. with a law that has no atoms and full support. Either the choice probabilities are logit,
or one fixed economy has at least three equilibria for every CRRA and every CARA coefficient in
`[0, ε)`, risk neutrality included. -/
theorem iid_dichotomy (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    (∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ) ∨
    ∃ E : Economy (Fin 3) Unit Unit, E.β = β ∧ E.δ = δ ∧ StrictAnti E.EV ∧ StrictAnti E.EQ ∧
      (∀ j, 0 < E.EQ j) ∧ (∀ p ∈ E.priceBox, ∀ x j, 0 < E.cons p x j) ∧
      ∃ ε > 0, ∀ γ, 0 ≤ γ → γ < ε →
        ThreeEquilibria E (arum (iid ν)) (crra γ) ∧ ThreeEquilibria E (arum (iid ν)) (cara γ) := by
  by_cases h : ∃ κ, 0 ≤ κ ∧ arum (iid ν) = logit κ
  · exact Or.inl h
  · exact Or.inr ((iid_exchangeable ν).multiplicity h hβ hδ)

end OR01
