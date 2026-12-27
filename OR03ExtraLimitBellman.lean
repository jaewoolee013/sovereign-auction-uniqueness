import OR03ExtraLimitCash

/-! Bellman verification with two default regions, retaining each positive part.
Strict issuance incentives do not require a strictly positive last price. -/
open MeasureTheory
namespace OR03.Full.Extra.Third
open ContinuousDebt
noncomputable section

def payoff (c b x : ℝ) := 20 - b + cash c x + 1/2 * cont c x + eps x x

lemma valueForm (c : ℝ) (s : Fin 2) (b : ℝ) :
    (profile c).V s b = max (32+c-b) (vd s) := by
  change (if decide (vd s ≤ 32+c-b) then 32+c-b else vd s) = _
  by_cases h : vd s ≤ 32+c-b
  · simp [h]
  · simp [h,max_eq_right (not_le.mp h).le]

lemma valueBound (c : ℝ) (s : Fin 2) {a b : ℝ} (hab : a ≤ b) :
    (profile c).V s b ≤ (profile c).V s a ∧ (profile c).V s a ≤ (profile c).V s b + (b-a) := by
  rw [valueForm,valueForm]
  exact ⟨max_le_max (by linarith) le_rfl,
    max_le (by linarith [le_max_left (32+c-b) (vd s)]) (by linarith [le_max_right (32+c-b) (vd s)])⟩

lemma contBound (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    cont c b ≤ cont c a ∧ cont c a ≤ cont c b + (b-a) := by
  obtain ⟨h1,h2⟩ := valueBound c 0 hab
  obtain ⟨h3,h4⟩ := valueBound c 1 hab
  unfold cont
  constructor <;> linarith

lemma contFormula (c : ℝ) :
    cont c = fun x => 32 + c - x + 1/2 * (max (x-c) 0 + max (x-(c+4)) 0) := by
  funext x
  unfold cont
  rw [valueForm,valueForm]
  change (max (32+c-x) 28 + max (32+c-x) 32)/2 = _
  simp only [max_def]
  split_ifs <;> linarith

lemma contContinuous (c : ℝ) : Continuous (cont c) := by
  rw [contFormula]
  fun_prop

variable {c : ℝ} (hc : c ∈ Set.Icc (4:ℝ) (43/10))

lemma chosenEq (c b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (profile c).chosen b x = payoff c b x := by
  change 20 - b + (∫ t in Set.Ioc 0 x, rate c t) + 1/2 * cont c x + eps x x = _
  rw [prefix_pays c hx]
  rfl

include hc
lemma contExpectation :
    expect (cont c) = 32+c-15/2 + 1/2 * (((10-c)/2+(10-c)^2/40) +
      ((10-(c+4))/2+(10-(c+4))^2/40)) := by
  obtain ⟨hl,hu⟩ := thresholds hc
  have hi := continuous_id'.intervalIntegrable (μ:=volume) (0:ℝ) 10
  have hj (a : ℝ) : IntervalIntegrable (fun t => max (t-a) 0) volume 0 10 :=
    (show Continuous (fun t => max (t-a) 0) by fun_prop).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun x => max (x-c) 0 + max (x-(c+4)) 0) volume 0 10 :=
    (hj c).add (hj (c+4))
  rw [contFormula, expect_add (f:=fun x => 32+c-x) (intervalIntegrable_const.sub hi) (hs.const_mul _),
    expect_sub intervalIntegrable_const hi,expect_const,expect_id,expect_const_mul,
    expect_add (hj c) (hj (c+4)),expect_pos hl.1 hl.2,expect_pos hu.1 hu.2]

lemma integrablePayoff (b : ℝ) : Integrable (payoff c b) ν := by
  rw [int_iff]
  apply Continuous.intervalIntegrable
  unfold payoff
  simp_rw [eps_diag]
  exact ((continuous_const.add (rev_cont hc)).add
    (continuous_const.mul (contContinuous c))).add continuous_const

lemma bellman (hr : residual c = 0) (b : ℝ) :
    32+c-b = ∫ x, payoff c b x ∂ν := by
  rw [int_expect (integrablePayoff hc b)]
  have hi := (rev_cont hc).intervalIntegrable (μ:=volume) 0 10
  have hj := ((contContinuous c).intervalIntegrable (μ:=volume) 0 10).const_mul (1/2)
  have hb : IntervalIntegrable (fun _ => 20 - b) volume 0 10 := intervalIntegrable_const
  have hv : payoff c b =
      (fun x => 20 - b + cash c x + 1/2 * cont c x + (-33/200)) := by
    funext x; unfold payoff; rw [eps_diag]
  rw [hv,expect_add (f:=fun x => 20-b+cash c x + 1/2 * cont c x)
    ((hb.add hi).add hj) intervalIntegrable_const,
    expect_add (f:=fun x => 20-b+cash c x) (hb.add hi) hj,
    expect_add hb hi, expect_const, expect_const_mul, expect_const, expect_cash hc, contExpectation hc]
  unfold residual at hr
  linarith

lemma target_opt (b : ℝ) {x z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10)
    (hz : z ∈ Set.Icc (0:ℝ) 10) (hne : z ≠ x) :
    20 - b + cash c z + 1/2 * cont c z + eps x z < payoff c b x := by
  unfold payoff
  rw [eps_diag,eps]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h.le]
    linarith [(rev_bounds hc h.le).1,(contBound c h.le).2]
  · rw [ite_eq_right (not_le.mpr h)]
    linarith [(rev_bounds hc h.le).2,(contBound c h.le).1,hz.2,hx.1]

lemma bounded_deviation (b x : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 10)
    {S : Set ℝ} (hf : Fill S z) : (profile c).pay b x z S ≤
      20 - b + cash c z + 1/2 * cont c z + eps x z := by
  exact add_le_add_left (add_le_add_left (add_le_add_right
    (prefix_best hc hz hf.1 hf.2.1 hf.2.2) _) _) _

theorem strictDeviation (b : ℝ) {x z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10)
    (hz : z ∈ Set.Icc (0:ℝ) 10) {S : Set ℝ} (hf : Fill S z) (hne : z ≠ x) :
    (profile c).pay b x z S < (profile c).chosen b x := by
  rw [chosenEq c b hx.1]
  exact (bounded_deviation hc b x hz hf).trans_lt (target_opt hc b hx hz hne)

end
end OR03.Full.Extra.Third
