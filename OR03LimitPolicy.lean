import OR03LimitCash

/-! Uniform convergence of repayment and continuation values, and pointwise
policy convergence. At the default tie we specify a left approximation.
There is no assertion that ordinary nearest-grid decisions commute with ties. -/
open OR02 Filter Topology MeasureTheory
namespace OR03.Full.ContinuousDebt
noncomputable section

variable {n : ℕ} {B : Fin (n+2) → ℝ} {k h : ℝ} {high : Bool}

lemma state_error (hy : Approx (z B) h) (hk : |k - K high| ≤ 7*h)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10) :
    |k - z B b - R high b| ≤ 8*h := by
  obtain ⟨_,a,d'⟩ := hy.floor b hb
  rw [abs_le] at hk ⊢
  unfold R; constructor <;> linarith [hy.size.1]

lemma decision_away (hy : Approx (z B) h) (hk : |k - K high| ≤ 7*h)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10) (s : Fin 2)
    (hsep : 8*h < |R high b - vd s|) :
    action B k s (idx B b) = d high s b ∧ gbond (action B k) s (idx B b) = Q high s b := by
  have e := abs_le.mp (state_error hy hk hb)
  have hd : action B k s (idx B b) = d high s b := by
    change decide (vd s ≤ k - z B b) = decide (vd s ≤ R high b)
    rcases lt_abs.mp hsep with u|u
    · simp [show vd s ≤ k - z B b by linarith, show vd s ≤ R high b by linarith]
    · simp [show ¬vd s ≤ k - z B b by linarith, show ¬vd s ≤ R high b by linarith]
  exact ⟨hd,by simp only [gbond, Q, hd]⟩

lemma identify_tie {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10) {s : Fin 2}
    (ht : R high b = vd s) : high = false ∧ s = 1 ∧ b = 8 := by
  have hu := hb.2
  cases high <;> fin_cases s <;> norm_num [R,K,vd] at ht ⊢ <;> linarith

/-- The tie is resolved in favor of repayment. For any admissible menu,
select the floor at 8 - 7h. Its debt is within 8h and its action is exact. -/
lemma decision_tie (hy : Approx (z B) h) (hk : |k - 40| ≤ 7*h) :
    0 ≤ 8 - z B (8 - 7*h) ∧ 8 - z B (8 - 7*h) ≤ 8*h ∧
    action B k 1 (idx B (8 - 7*h)) = d false 1 8 ∧ d false 1 8 = true ∧
    gbond (action B k) 1 (idx B (8 - 7*h)) = Q false 1 8 := by
  have hb : 8 - 7*h ∈ Set.Icc (0:ℝ) 10 := ⟨by linarith [hy.size.2],by linarith [hy.size.1]⟩
  obtain ⟨_,a,d'⟩ := hy.floor _ hb
  have hd : action B k 1 (idx B (8 - 7*h)) = true := by
    apply decide_eq_true
    change 32 ≤ k - z B (8 - 7*h)
    linarith [(abs_le.mp hk).1]
  have he : d false 1 8 = true := by norm_num [d,R,K,vd]
  exact ⟨by linarith [hy.size.1],by linarith,hd.trans he.symm,he,by simp [gbond,Q,hd,he]⟩

lemma V_grid (B : Fin (n+2) → ℝ) (k : ℝ) (s : Fin 2) (j : Fin (n+2)) :
    Repeated.cont (value B k) vd (action B k) s j = max (k - B j) (vd s) := by
  by_cases h : vd s ≤ k - B j
  · simp [Repeated.cont,action,value,h]
  · simp [Repeated.cont,action,value,h,max_eq_right (not_le.mp h).le]

lemma V_error (hy : Approx (z B) h) (hk : |k - K high| ≤ 7*h)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10) (s : Fin 2) :
    |Repeated.cont (value B k) vd (action B k) s (idx B b) - V high s b| ≤ 8*h := by
  rw [V_grid, V_eq]
  change |max (k-z B b) (vd s) - max (R high b) (vd s)| ≤ 8*h
  have e := abs_le.mp (state_error hy hk hb)
  rw [abs_le, max_def, max_def]
  split_ifs <;> constructor <;> linarith [hy.size.1]

lemma future_error (hB : StrictMono B) (hy : Approx (z B) h) (hk : |k - K high| ≤ 7*h)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) (s : Fin 2) (i : Fin (n+2)) :
    |(stage B hB k s i).EV (idx B x) - future high x| ≤ 8*h := by
  have a := abs_le.mp (V_error hy hk hx 0)
  have b := abs_le.mp (V_error hy hk hx 1)
  unfold stage FiniteDebt.economy future
  rw [grid_EV, abs_le]
  constructor <;> linarith

lemma target_eps_error (hy : Approx (z B) h) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) :
    |shockVec B x (idx B x) - eps x x| ≤ 2*h := by
  obtain ⟨_,a,d'⟩ := hy.floor x hx
  change |eps x (z B x) - eps x x| ≤ 2*h
  rw [eps_diag, eps, ite_eq_left a, abs_le]
  constructor <;> linarith

/-- Realized present utility plus discounted continuation converges uniformly.
The inherited debt and the private target may be anywhere in the full interval. -/
theorem payoff_approx (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10)
    {L : Type*} [Fintype L] {bk : Quotes L} {o : Outcome (Fin (n+2)) L}
    {s : Fin 2} {b x : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 10) (hx : x ∈ Set.Icc (0:ℝ) 10)
    (quoted : ∀ t ∈ Set.Ioc (0:ℝ) 10, bk.bid.IsPriceAt t (txn B (w B) k t))
    (hp : Near B k h high) (hy : Approx (z B) h) (hk : |k - K high| ≤ 7*h)
    (hf : Feasible (stage B hB k s (idx B b)) bk o) (ho : o.debt = idx B x) :
    |payoff (stage B hB k s (idx B b)) id bk () (shockVec B x) o - chosenPay high b x| ≤
      57/5*h := by
  have pa := abs_le.mp (cash_approx hB h0 hT quoted hp hy hf hx ho)
  have pb := abs_le.mp (future_error hB hy hk hx s (idx B b))
  have pc := abs_le.mp (target_eps_error hy hx)
  obtain ⟨_,pd,pe⟩ := hy.floor b hb
  unfold payoff chosenPay
  rw [ho]
  change |20 - 0 - z B b + cash bk o + 1/2 * (stage B hB k s (idx B b)).EV (idx B x) +
    shockVec B x (idx B x) - (20 - b + rev high x + 1/2 * future high x + eps x x)| ≤ 57/5*h
  rw [abs_le]
  constructor <;> linarith

end
end OR03.Full.ContinuousDebt
