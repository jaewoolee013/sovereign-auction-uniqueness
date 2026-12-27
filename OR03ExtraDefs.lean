import OR03Combined

/-! An additional pair of default cutoffs. At this branch both public states
default at the upper end, so some purchased units have zero price. -/
namespace OR03.Full.Extra
noncomputable section

def residual (c : ℝ) := 619/100 - 174/100*c + 13/200*c^2
def rhs (y : ℝ → ℝ) (c : ℝ) :=
  highValue y - 32 - 4/5*(loss y c + loss y (c+4)) +
    1/2*(excess y c + excess y (c+4))
def unitPay (c x : ℝ) : ℝ :=
  4/5 - (if c < x then 2/5 else 0) - (if c+4 < x then 2/5 else 0)
def rate (c t : ℝ) :=
  4/5 - 2/5*((20-c)/(20-min t c)) - 2/5*((20-(c+4))/(20-min t (c+4)))
def bid {n : ℕ} (B : Fin (n+2) → ℝ) (c t : ℝ) :=
  OR01.avg (Finset.univ.filter (fun j => t ≤ B j)) (w B) (fun j => unitPay c (B j))
end
end OR03.Full.Extra
