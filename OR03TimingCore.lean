import OR02GumbelMean
import OR02LongCrra

/-!
# Finite-debt timing counterexample: common primitives

The government sees the two private taste shocks before deciding on default.
Default gives no taste utility. At equality choose default, which has no consequence
for a law with atomless marginals. There is one positive tranche, of size b.
-/
open Finset MeasureTheory Filter Topology OR01 OR02
noncomputable section
namespace OR03.Timing

abbrev I := Fin 2
abbrev Shock := I → ℝ
abbrev Val := I → I → ℝ

def β : ℝ := 1 / 100
def δ : ℝ := 4 / 5
lemma delta_pos : 0 < δ := by norm_num [δ]

def cost (b : ℝ) : I → ℝ := ![b, 2 * b / 5]

def v0 (b : ℝ) (u : ℝ → ℝ) (V : Val) (i : I) : ℝ :=
  u (b + 1 - ![0, b] i) + β * ((V 0 0 + V 1 0) / 2)

def v1 (b : ℝ) (u : ℝ → ℝ) (t : ℝ) (V : Val) (i : I) : ℝ :=
  u (b + 1 - ![0, b] i + t * b) + β * ((V 0 1 + V 1 1) / 2)

def rep (a c : ℝ) (ε : Shock) := max (a + ε 0) (c + ε 1)

def prob (M : Measure Shock) (d a c : ℝ) := M.real {ε | d < rep a c ε}

/-- The collapsed equations, before implementing the closed-form two-debt bid book. -/
structure Post (M : Measure Shock) (b : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (D : I → ℝ) (V Q : Val) : Prop where
  exclusion : ∀ s, D s = u (b + 1) - cost b s + β * ((D 0 + D 1) / 2)
  value : ∀ s i, V s i = ∫ ε, max (D s) (rep (v0 b u V i) (v1 b u t V i) ε) ∂M
  lender : ∀ s i, Q s i = prob M (D s) (v0 b u V i) (v1 b u t V i)
  price : t = δ * ((Q 0 1 + Q 1 1) / 2)

end OR03.Timing
