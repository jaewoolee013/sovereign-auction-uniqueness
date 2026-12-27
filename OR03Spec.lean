import OR02Source

/-! A single economy, restricted to any feasible debt set containing 0 and 10. -/
namespace OR03
noncomputable section
def k (high : Bool) : ℝ := if high then 43 else 198/5
def price (high : Bool) : ℝ := if high then 4/5 else 2/5
def vd : Fin 2 → ℝ := ![28,32]
def cost : Fin 2 → ℝ := ![7,3]
def vr (high : Bool) (b : ℝ) : ℝ := k high - b
def repays (high : Bool) (s : Fin 2) (b : ℝ) : Bool := decide (vd s ≤ vr high b)
def shock (pos : Bool) (b : ℝ) : ℝ := (if pos then 2 else -2) * b - 10
def book (high : Bool) : OR02.Quotes Unit :=
  ⟨⟨fun _ => price high, fun _ => 10, fun _ => by norm_num⟩,
   ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩⟩
end
end OR03
