import OR03TimingBounds

/-! Verification of the two equilibria of the same economy before the shocks are known. -/

open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing
variable {M : Measure Shock} [IsProbabilityMeasure M] {b : ℝ} {u : ℝ → ℝ}

def prePrice (low : Bool) : ℝ := if low then 2/5 else 4/5

def preR (hM : FiniteMom M) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) (i : I) :=
  emax M (v0 b u (valAt hM false b u t) i) (v1 b u t (valAt hM false b u t) i)

lemma preR_bounds (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) {t : ℝ} (ht : t ∈ band) (i : I) :
    |preR hM b u t i - (b - ![0,b] i + t*b)| ≤ 32*b/1000 := by
  have k := abs_le.mp (emax_error hM (v0 b u (valAt hM false b u t) i)
    (v1 b u t (valAt hM false b u t) i))
  obtain ⟨ha,hc⟩ := score_bounds hM hb hK hu false ht i
  have h0 := abs_le.mp ha
  have h1 := abs_le.mp hc
  have hm := mul_le_mul_of_nonneg_right ht.1 hb.le
  have hl : v0 b u (valAt hM false b u t) i ≤ v1 b u t (valAt hM false b u t) i := by
    linarith
  rw [max_eq_right hl] at k
  unfold preR
  rw [abs_le]
  constructor <;> linarith

lemma pre_decision (hM : FiniteMom M) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) (low : Bool) (s i : I) :
    (before low s i = true → outside b u s < preR hM b u (prePrice low) i) ∧
    (before low s i = false → preR hM b u (prePrice low) i < outside b u s) := by
  have ht : prePrice low ∈ band := by cases low <;> norm_num [prePrice,band]
  have h := abs_le.mp (preR_bounds hM hb hK hu ht i)
  obtain ⟨⟨d0,d0'⟩,⟨d1,d1'⟩⟩ := outside_bounds hb hu
  cases low <;> fin_cases s <;> fin_cases i <;>
    simp [before, prePrice] at h ⊢ <;> linarith

lemma pre_equilibrium (hM : FiniteMom M) (hties : NoTies M)
    (hpos : ∀ v j, 0 < choiceLaw M v j) (hb : 0 < b) (hK : K M ≤ b / 1000)
    (hu : LinearBand b u) (low : Bool) : Pre M b hb u low (prePrice low) := by
  set r := preR hM b u (prePrice low)
  set D := outside b u
  set V := valAt hM false b u (prePrice low)
  have hd : ∀ s i, (before low s i = true → D s < r i) ∧
      (before low s i = false → r i < D s) := pre_decision hM hb hK hu low
  have hV : Repeated.cont (fun _ => r) D (before low) = V := by
    funext s i
    change (if before low s i then r i else D s) =
      valAt hM false b u (prePrice low) s i
    rw [valAt_eq]
    change (if before low s i then r i else D s) = max (D s) (r i)
    split_ifs with h
    · exact (max_eq_right ((hd s i).1 h).le).symm
    · exact (max_eq_left ((hd s i).2 (by simpa using h)).le).symm
  have hp : δ * ((bond (before low) 0 1 + bond (before low) 1 1) / 2) = prePrice low := by
    cases low <;> norm_num [δ, bond, before, prePrice]
  have hr : ∀ i, r i = bellman M β δ (b+1) b u (before low) D r i := by
    intro i
    unfold bellman
    rw [hV, hp]
    rfl
  obtain ⟨q,o,hq,ht⟩ := coarse_markov delta_pos hb hties hpos hr
    (outside_eq b u) (fun s i => ⟨fun h => ((hd s i).1 h).le, fun h => ((hd s i).2 h).le⟩)
  exact ⟨r,D,q,o,hq,hd,fun s i x c hx hx' hc => (ht s i x c hx hx' hc).trans hp⟩

end OR03.Timing
