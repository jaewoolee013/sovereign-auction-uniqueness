import OR03LimitRevenue
import OR03FloorLaw

/-! Optimal issuance and the infinite-horizon recursion in the full-support
continuum model. The expected payoffs are with respect to the actual fixed
target law ν also used to form the finite-grid probabilities. -/
open MeasureTheory
namespace OR03.Full.ContinuousDebt
noncomputable section

lemma V_eq (high : Bool) (s : Fin 2) (b : ℝ) :
    V high s b = max (R high b) (vd s) := by
  by_cases h : vd s ≤ R high b
  · simp [V, d, h, max_eq_left h]
  · simp [V, d, h, max_eq_right (not_le.mp h).le]

lemma V_cont (high : Bool) (s : Fin 2) : Continuous (V high s) := by
  simp_rw [show V high s = fun b => max (R high b) (vd s) from funext (V_eq high s)]
  exact (continuous_const.sub continuous_id').max continuous_const

lemma future_cont (high : Bool) : Continuous (future high) :=
  ((V_cont high 0).add (V_cont high 1)).div_const _

lemma V_bounds (high : Bool) (s : Fin 2) {a b : ℝ} (hab : a ≤ b) :
    V high s b ≤ V high s a ∧ V high s a ≤ V high s b + (b-a) := by
  rw [V_eq, V_eq]
  unfold R
  exact ⟨max_le_max (by linarith) le_rfl,
    max_le (by linarith [le_max_left (K high - b) (vd s)])
      (by linarith [le_max_right (K high - b) (vd s)])⟩

lemma future_bounds (high : Bool) {a b : ℝ} (hab : a ≤ b) :
    future high b ≤ future high a ∧ future high a ≤ future high b + (b-a) := by
  obtain ⟨h1,h2⟩ := V_bounds high 0 hab
  obtain ⟨h3,h4⟩ := V_bounds high 1 hab
  unfold future
  constructor <;> linarith

lemma expect_future (high : Bool) :
    expect (future high) = if high then 3667/100 else 661/20 := by
  have hi := continuous_id'.intervalIntegrable (μ:=volume) (0:ℝ) 10
  cases high
  · have h : ∀ x ∈ Set.Icc (0:ℝ) 10, future false x = 40 - x + 1/2 * max (x - 8) 0 := by
      intro x hx
      unfold future
      rw [V_eq, V_eq]
      norm_num [R, K, vd]
      have hh := hx.2
      rcases le_total x 8 with h|h
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    have hm : Continuous (fun x : ℝ => max (x-8) 0) := by fun_prop
    rw [expect_congr (g:=fun x => 40 - x + 1/2 * max (x - 8) 0) h,
      expect_add (f := fun x => 40 - x) (intervalIntegrable_const.sub hi)
        ((hm.intervalIntegrable _ _).const_mul _),
      expect_sub intervalIntegrable_const hi, expect_const, expect_id, expect_const_mul,
      expect_pos (c:=8) (by norm_num) (by norm_num)]
    norm_num
  · have h : ∀ x ∈ Set.Icc (0:ℝ) 10, future true x = 4417/100 - x := by
      intro x hx
      unfold future
      rw [V_eq, V_eq]
      norm_num [R, K, vd]
      have hh := hx.2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rw [expect_congr (g:=fun x => 4417/100 - x) h,
      expect_sub intervalIntegrable_const hi, expect_const, expect_id]
    norm_num

/-- Optimized repayment payoff if the target x is honored. -/
def chosenPay (high : Bool) (b x : ℝ) : ℝ :=
  20 - b + rev high x + 1/2 * future high x + eps x x

lemma eps_diag (x : ℝ) : eps x x = -33/200 := by
  simp [eps]; ring

lemma chosen_int (high : Bool) (b : ℝ) : Integrable (chosenPay high b) ν := by
  rw [int_iff]
  apply Continuous.intervalIntegrable
  unfold chosenPay
  simp_rw [eps_diag]
  exact ((continuous_const.add (rev_cont high)).add
    (continuous_const.mul (future_cont high))).add continuous_const

lemma bellman (high : Bool) (b : ℝ) :
    R high b = ∫ x, chosenPay high b x ∂ν := by
  rw [int_expect (chosen_int high b)]
  have hi := (rev_cont high).intervalIntegrable (μ:=volume) 0 10
  have hj := ((future_cont high).intervalIntegrable (μ:=volume) 0 10).const_mul (1/2)
  have hc : IntervalIntegrable (fun _ => 20 - b) volume 0 10 := intervalIntegrable_const
  have he : (fun x => eps x x) = (fun _ => (-33:ℝ)/200) := funext eps_diag
  have hv : chosenPay high b =
      (fun x => 20 - b + rev high x + 1/2 * future high x + (-33/200)) := by
    funext x; unfold chosenPay; rw [eps_diag]
  rw [hv, expect_add (f := fun x => 20 - b + rev high x + 1/2 * future high x)
    ((hc.add hi).add hj) intervalIntegrable_const,
    expect_add (f:=fun x => 20 - b + rev high x) (hc.add hi) hj,
    expect_add hc hi, expect_const, expect_const_mul, expect_const, expect_cash, expect_future]
  cases high <;> norm_num [R,K] <;> ring

/-- Strict optimality against every other quantity under prefix allocation. -/
lemma target_opt (high : Bool) (b : ℝ) {x z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 10) (hz : z ∈ Set.Icc (0:ℝ) 10) (hne : z ≠ x) :
    20 - b + rev high z + 1/2 * future high z + eps x z < chosenPay high b x := by
  unfold chosenPay
  rw [eps_diag, eps]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h.le]
    linarith [(rev_bounds high h.le).1, (future_bounds high h.le).2]
  · rw [ite_eq_right (not_le.mpr h)]
    linarith [(rev_bounds high h.le).2, (future_bounds high h.le).1, hz.2, hx.1]

lemma sale_measure {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    ν.real {x | t ≤ x} = (20 - t)/20 := by
  have e : sale t = (Set.Ici t).indicator (fun _ => 1) := by
    funext x; simp [sale, Set.indicator]
  have h := int_expect ((int_iff _).mpr (sale_integrable t))
  rw [sale_expect ht, e, integral_indicator measurableSet_Ici, setIntegral_const,
    smul_eq_mul, mul_one] at h
  exact h

lemma zeroProfit_measure (high : Bool) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    q high t * ν.real {x | t ≤ x} = 4/5 * ∫ x in {x | t ≤ x}, bond high x ∂ν := by
  have e : payout high t = (Set.Ici t).indicator (bond high) := by
    funext x; simp [payout, Set.indicator]
  have h := zeroProfit high ht
  rw [sale_expect ht, ← int_expect ((int_iff _).mpr (payout_integrable high t)),
    e, integral_indicator measurableSet_Ici] at h
  rw [sale_measure ht]
  exact h

lemma full_support {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 10) :
    ν.real (Set.Ioo a b) = (b-a)/20 := by
  have h := int_expect ((integrable_const (μ:=ν) (1:ℝ)).indicator
    (measurableSet_Ioo (a:=a) (b:=b)))
  rw [open_mass h0 hab h1, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    mul_one] at h
  exact h

end
end OR03.Full.ContinuousDebt
