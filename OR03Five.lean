import OR03ThreeGrid

/-! Five different default probabilities for the same 206-point menu.
The two double-cutoff branches lie in adjacent pairs of cells. They are
checked using the telescoping affine-tail identity, without evaluating
the Bellman operator numerically. -/

open Set
namespace OR03.Full.Five
noncomputable section
variable {n : ℕ} {B : Fin (n+2) → ℝ} {h t c : ℝ}

lemma both_cells (E : Aligned.EqualSteps B h)
    (ht : t ∈ range B) (hu : t + 4 ∈ range B) (hc : t-h ≤ c ∧ c < t) :
    Extra.rhs (z B) c =
      1217/100 - 23*h/20 - 4/5*((10-t)*(10+t-h)/40 + 5)
        + 1/2*((10-t)*(10+t-h-2*c)/40 + (10-c)/2)
        - 4/5*((10-(t+4))*(10+(t+4)-h)/40 + 5)
        + 1/2*((10-(t+4))*(10+(t+4)-h-2*(c+4))/40 + (10-(c+4))/2) ∧
    next B (32+c) = ((10-t)/20 + 1/2 + ((10-(t+4))/20 + 1/2))/2 := by
  have hd : t+4-h ≤ c+4 ∧ c+4 < t+4 := by constructor <;> linarith [hc.1,hc.2]
  obtain ⟨a,b⟩ := Aligned.formulas E ht hc
  obtain ⟨d,e⟩ := Aligned.formulas E hu hd
  constructor
  · unfold response highValue at a d
    unfold Extra.rhs highValue
    rw [Aligned.mean E] at a d ⊢
    linarith only [a,d]
  · rw [Extra.split_next,b,e]

abbrev G := uniform 204
def cLower : ℝ := 237757/56826
def cUpper : ℝ := 1191129/283720

lemma menu :
    Aligned.EqualSteps G (2/41) ∧ (8:ℝ) ∈ range G ∧ 8-2/41 ∈ range G := by
  have e := Aligned.aligned_family 40 (by decide)
  change Aligned.EqualSteps G (10/((205:ℕ):ℝ)) ∧ (8:ℝ) ∈ range G ∧
    8-10/((205:ℕ):ℝ) ∈ range G at e
  rwa [show (10:ℝ)/((205:ℕ):ℝ) = 2/41 by norm_num] at e

lemma lower :
    Extra.Executed G menu.1.inc cLower ∧ next G (32+cLower) = 283/410 := by
  have ht : (172/41:ℝ) ∈ range G := by
    refine ⟨⟨86, by decide⟩, ?_⟩
    norm_num [G, uniform]
  have hu : (172/41:ℝ) + 4 ∈ range G := by
    refine ⟨⟨168, by decide⟩, ?_⟩
    norm_num [G, uniform]
  have hc : 172/41 - 2/41 ≤ cLower ∧ cLower < 172/41 := by norm_num [cLower]
  obtain ⟨a,b⟩ := both_cells menu.1 ht hu hc
  refine ⟨Extra.markov_extra menu.1.inc menu.1.bot menu.1.top (by norm_num [cLower]) ?_, ?_⟩
  · rw [a]
    norm_num [cLower]
  · rw [b]
    norm_num

lemma upper :
    Extra.Executed G menu.1.inc cUpper ∧ next G (32+cUpper) = 141/205 := by
  have ht : (174/41:ℝ) ∈ range G := by
    refine ⟨⟨87, by decide⟩, ?_⟩
    norm_num [G, uniform]
  have hu : (174/41:ℝ) + 4 ∈ range G := by
    refine ⟨⟨169, by decide⟩, ?_⟩
    norm_num [G, uniform]
  have hc : 174/41 - 2/41 ≤ cUpper ∧ cUpper < 174/41 := by norm_num [cUpper]
  obtain ⟨a,b⟩ := both_cells menu.1 ht hu hc
  refine ⟨Extra.markov_extra menu.1.inc menu.1.bot menu.1.top (by norm_num [cUpper]) ?_, ?_⟩
  · rw [a]
    norm_num [cUpper]
  · rw [b]
    norm_num

/-- All five outcomes use the same economic primitives and law, with no
    state or zero-probability menu change to create the differences. -/
theorem five_markov :
    (∃ H, Implemented G menu.1.inc H ∧ next G H = 0) ∧
    (∃ L, Implemented G menu.1.inc L ∧ next G L = 3/10) ∧
    (∃ L, Implemented G menu.1.inc L ∧ next G L = 247/820) ∧
    (Extra.Executed G menu.1.inc cUpper ∧ next G (32+cUpper) = 141/205) ∧
    (Extra.Executed G menu.1.inc cLower ∧ next G (32+cLower) = 283/410) ∧
    (0:ℝ) < 3/10 ∧ (3/10:ℝ) < 247/820 ∧
    (247/820:ℝ) < 141/205 ∧ (141/205:ℝ) < 283/410 := by
  obtain ⟨a,b,d,e,f,_⟩ := Aligned.three_aligned menu.1 menu.2.1 menu.2.2
  refine ⟨a, ⟨_,b,e⟩, ⟨_,d,f.trans (by norm_num)⟩, upper, lower, ?_⟩
  norm_num

end
end OR03.Full.Five
