import OR03LimitLaw

namespace OR03.Full
noncomputable section

variable {n : ℕ}

def Root (B w : Fin (n+2) → ℝ) (K : ℝ) : Prop :=
  K = 40 - 33/100 + 3/5 * (∑ j, w j * B j) - 4 * (15/2 - ∑ j, w j * B j)
    - 4/5 * (∑ j, w j * (if K-32 < B j then B j else 0))
    + 1/2 * (∑ j, w j * max (B j - (K-32)) 0)

def txn (B w : Fin (n+2) → ℝ) (K t : ℝ) : ℝ :=
  OR01.avg (Finset.univ.filter (fun j => t ≤ B j)) w (fun j => if K-32 < B j then 2/5 else 4/5)

end
end OR03.Full
