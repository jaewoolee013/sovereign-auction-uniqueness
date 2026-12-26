import OR02Pair

/-!
# O-R02, choice probabilities as functions of the values; dropping alternatives

The choice law of shocks without ties is continuous in the values, and an alternative whose value
goes to minus infinity can be dropped.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OR02

open OR01

lemma tendsto_choiceLaw {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f : α → ι → ℝ} {v : ι → ℝ} (hf : Tendsto f l (𝓝 v)) (j : ι) :
    Tendsto (fun a => choiceLaw M (f a) j) l (𝓝 (choiceLaw M v j)) := by
  unfold choiceLaw
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure l (measurableSet_best v j)
    (fun a => measurableSet_best (f a) j) ?_
  have hnull : ∀ᵐ ε ∂M, ∀ i, i ≠ j → v i + ε i ≠ v j + ε j := by
    rw [ae_all_iff]
    intro i
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hties i j h (v j - v i))] with ε hε _ heq
      exact hε (show ε i - ε j = v j - v i by linarith)
  filter_upwards [hnull] with ε hε
  have hc : ∀ i, Tendsto (fun a => f a i + ε i) l (𝓝 (v i + ε i)) := fun i =>
    ((tendsto_pi_nhds.1 hf) i).add_const _
  by_cases hbest : ∀ i, v i + ε i ≤ v j + ε j
  · have h1 : ∀ i, ∀ᶠ a in l, f a i + ε i ≤ f a j + ε j := fun i => by
      by_cases hij : i = j
      · subst hij; exact Eventually.of_forall fun _ => le_rfl
      · exact ((hc i).eventually_lt (hc j) (lt_of_le_of_ne (hbest i) (hε i hij))).mono
          fun _ h => h.le
    filter_upwards [eventually_all.2 h1] with a ha
    exact ⟨fun _ => hbest, fun _ => ha⟩
  · push Not at hbest
    obtain ⟨i, hi⟩ := hbest
    filter_upwards [(hc j).eventually_lt (hc i) hi] with a ha
    exact ⟨fun h => absurd (h i) (not_le.2 ha), fun h => absurd (h i) (not_le.2 hi)⟩

lemma continuous_choiceLaw {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] (hties : NoTies M) (j : ι) : Continuous fun v => choiceLaw M v j :=
  continuous_iff_continuousAt.2 fun _ => tendsto_choiceLaw hties tendsto_id j

/-- Adding a constant to every value changes nothing. -/
lemma choiceLaw_add_const {ι : Type*} [Fintype ι] (M : Measure (ι → ℝ)) (v : ι → ℝ) (c : ℝ) (j : ι) :
    choiceLaw M (fun i => v i + c) j = choiceLaw M v j := by
  unfold choiceLaw
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> linarith

/-- The positions of an injective map see independent draws from the same law. -/
lemma measurePreserving_precomp {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {e : κ → ι} (he : Function.Injective e) :
    MeasurePreserving (fun (ε : ι → ℝ) k => ε (e k)) (Measure.pi fun _ : ι => ν)
      (Measure.pi fun _ : κ => ν) := by
  refine ⟨by fun_prop, ?_⟩
  have h := iIndepFun_pi (μ := fun _ : ι => ν) (X := fun _ x => x) (fun _ => aemeasurable_id)
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply (e k)).aemeasurable)).1
    (h.precomp he)
  rw [h2]
  congr 1
  funext k
  exact (measurePreserving_eval (fun _ : ι => ν) (e k)).map_eq

/-- **Dropping alternatives.** If the values of the first `n` alternatives go to minus infinity, the
probabilities of the other `m` converge to those of the choice among these `m` alone. -/
lemma tendsto_drop {n m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {w : ℕ → Fin n → ℝ}
    (hw : ∀ i, Tendsto (fun K => w K i) atTop atBot) (v : Fin m → ℝ) (j : Fin m) :
    Tendsto (fun K => choiceLaw (Measure.pi fun _ : Fin (n + m) => ν) (Fin.append (w K) v)
      (Fin.natAdd n j)) atTop (𝓝 (choiceLaw (Measure.pi fun _ : Fin m => ν) v j)) := by
  have hmp := measurePreserving_precomp ν (Fin.natAdd_injective m n)
  unfold choiceLaw
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  rw [← hmp.measure_preimage (measurableSet_best v j).nullMeasurableSet]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (hmp.measurable (measurableSet_best v j)) (fun K => measurableSet_best _ _) ?_
  refine Eventually.of_forall fun ε => ?_
  have h1 : ∀ i, ∀ᶠ K in atTop, w K i + ε (Fin.castAdd m i) ≤ v j + ε (Fin.natAdd n j) := fun i =>
    (((hw i).eventually_le_atBot (v j + ε (Fin.natAdd n j) - ε (Fin.castAdd m i)))).mono
      fun K h => by linarith
  filter_upwards [eventually_all.2 h1] with K hK
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.append_right]
  constructor
  · intro h i
    have := h (Fin.natAdd n i)
    rwa [Fin.append_right] at this
  · intro h i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hK i
    · rw [Fin.append_right]; exact h i

/-- Shocks of full support give every alternative a positive probability. -/
lemma choiceLaw_pos {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Measure (ι → ℝ)}
    [IsProbabilityMeasure M] [M.IsOpenPosMeasure] (v : ι → ℝ) (j : ι) :
    0 < choiceLaw M v j := by
  unfold choiceLaw
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  have hopen : IsOpen {ε : ι → ℝ | ∀ i, i ≠ j → v i + ε i < v j + ε j} := by
    have : {ε : ι → ℝ | ∀ i, i ≠ j → v i + ε i < v j + ε j}
        = ⋂ i, {ε | i ≠ j → v i + ε i < v j + ε j} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, true_implies]
      exact isOpen_lt (by fun_prop) (by fun_prop)
  have hne : {ε : ι → ℝ | ∀ i, i ≠ j → v i + ε i < v j + ε j}.Nonempty :=
    ⟨fun i => if i = j then -v i + 1 else -v i, fun i hi => by simp [hi]⟩
  refine (hopen.measure_pos M hne).trans_le (measure_mono fun ε hε i => ?_)
  by_cases h : i = j
  · rw [h]
  · exact (hε i h).le

end OR02
