import OR03TimingCore

open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

abbrev law (κ : ℝ) := Measure.pi fun _ : I => gumbel κ

def before (low : Bool) (s i : I) := !(low && decide (s = 1 ∧ i = 1))

def Pre (M : Measure Shock) (b : ℝ) (hb : 0 < b) (u : ℝ → ℝ)
    (low : Bool) (t : ℝ) : Prop :=
  ∃ (r D : I → ℝ) (q : I → I → Quotes I)
    (o : I → I → Unit → Shock → Outcome I I),
    (coarse β δ (b+1) b delta_pos hb).Markov (cost b) M u (fun _ => r) D
      (before low) (bond (before low)) q o ∧
    (∀ s i, (before low s i = true → D s < r i) ∧ (before low s i = false → r i < D s)) ∧
    ∀ s i x c, 0 < x → x ≤ b → (q s i).bid.IsPriceAt x c → c = t

def InBand (M : Measure Shock) (b : ℝ) (u : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ t ∈ Set.Ioo l r, ∃ (D : I → ℝ) (V Q : Val), Post M b u t D V Q

def Result (M : Measure Shock) (b : ℝ) (hb : 0 < b) (u : ℝ → ℝ) : Prop :=
  Pre M b hb u true (2/5) ∧ Pre M b hb u false (4/5) ∧
  InBand M b u (3/10) (1/2) ∧ InBand M b u (1/2) (7/10) ∧ InBand M b u (7/10) (4/5)

end OR03.Timing
