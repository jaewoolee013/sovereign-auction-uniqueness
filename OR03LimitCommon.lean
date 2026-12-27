import OR03Spec

/-! Arithmetic for any debt quantity, independent of the support of the feasible debt set. -/
namespace OR03
noncomputable section
def ev (high : Bool) (b : ℝ) : ℝ :=
  (1-1/2) * (if repays high 0 b then vr high b else vd 0) +
  (1/2) * (if repays high 1 b then vr high b else vd 1)
def gain (high : Bool) (b : ℝ) : ℝ := price high * b + 1/2 * ev high b

lemma uniqueHi (high : Bool) {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 10) :
    gain high b + shock true b < gain high 10 + shock true 10 := by
  cases high <;> norm_num [gain, ev, repays, vd, vr, k, price, shock] <;>
    split_ifs <;> linarith

lemma uniqueLo (high : Bool) {b : ℝ} (h0 : 0 < b) (h1 : b ≤ 10) :
    gain high b + shock false b < gain high 0 + shock false 0 := by
  cases high <;> norm_num [gain, ev, repays, vd, vr, k, price, shock] <;>
    split_ifs <;> linarith

lemma bellEq (high : Bool) :
    k high = 20 + ((gain high 10 + shock true 10) + (gain high 0 + shock false 0))/2 := by
  cases high <;> norm_num [gain, ev, repays, vd, vr, k, price, shock]
end
end OR03
