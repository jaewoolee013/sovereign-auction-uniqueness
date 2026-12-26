import OR02Law

/-!
# O-R02, three auction equilibria with any number of debt levels from three on

The economy of `OR02Endogenous` with `n` additional debt levels at which the government saves. Saving
more is worse and worse for an impatient government, so with a coarse enough grid of savings the
additional levels are chosen with small probability and the three equilibria survive.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OR02

open OR01

/-- Debt levels: `n` levels of savings, then `0`, `n1`, `n1 + n2`. -/
noncomputable def wideDebt (n : ℕ) (K n1 n2 : ℝ) : Fin (n + 3) → ℝ :=
  Fin.append (fun i : Fin n => -(((n : ℝ) - (i : ℕ)) * K)) ![0, n1, n1 + n2]

lemma steps_pos {n : ℕ} (i : Fin n) : (1 : ℝ) ≤ (n : ℝ) - (i : ℕ) := by
  have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  linarith

lemma left_lt_right {n m : ℕ} (i : Fin n) (j : Fin m) : Fin.castAdd m i < Fin.natAdd n j := by
  rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega

lemma three_strictMono {n1 n2 : ℝ} (h1 : 0 < n1) (h2 : 0 < n2) :
    StrictMono (![0, n1, n1 + n2] : Fin 3 → ℝ) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [h1, h2]

lemma wideDebt_strictMono {n : ℕ} {K n1 n2 : ℝ} (hK : 0 < K) (h1 : 0 < n1) (h2 : 0 < n2) :
    StrictMono (wideDebt n K n1 n2) := by
  have h3 := three_strictMono h1 h2
  intro a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> intro hab <;> unfold wideDebt
  · rw [Fin.append_left, Fin.append_left]
    have h : i < j := by
      rw [Fin.lt_def] at hab ⊢; simpa using hab
    have h' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
    nlinarith
  · rw [Fin.append_left, Fin.append_right]
    have := mul_pos (one_pos.trans_le (steps_pos i)) hK
    have h0 : (0 : ℝ) ≤ ![0, n1, n1 + n2] j := by
      fin_cases j <;> simp <;> linarith
    linarith
  · exact absurd hab (not_lt.2 (left_lt_right j i).le)
  · rw [Fin.append_right, Fin.append_right]
    exact h3 (by simpa using hab)

/-- Parameters of the economy. Repayment limits in period 2 are `τ1`, `n1 + τ2`, `n1 + n2 + 1` with
probabilities `1 - k1`, `k1 - k2`, `k2`; `K` is the grid step of the savings levels. -/
structure WideParams where
  K : ℝ
  β : ℝ
  δ : ℝ
  k1 : ℝ
  k2 : ℝ
  n1 : ℝ
  n2 : ℝ
  τ1 : ℝ
  τ2 : ℝ
  hK : 0 < K
  hβ : 0 < β
  hδ : 0 < δ
  h1 : 0 < n1
  h2 : 0 < n2
  h3 : 0 < k2
  h4 : k2 < k1
  h5 : k1 < 1
  t1 : 0 < τ1
  t1' : τ1 < n1
  t2 : 0 < τ2
  t2' : τ2 < n2

namespace WideParams

variable (A : WideParams) (n : ℕ)

/-- The two-period economy with additional savings levels. Income in period 1 is large enough to pay
for the largest savings. -/
noncomputable def wide : TwoPeriod (Fin (n + 3)) Unit (Fin 3) where
  debt := wideDebt n A.K A.n1 A.n2
  debt_mono := wideDebt_strictMono A.hK A.h1 A.h2
  due := 0
  y1 := 1 + A.δ * (n * A.K)
  g := fun _ => 0
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_sum := by simp
  y2 := fun _ => A.n1 + A.n2 + 2
  out := ![A.n1 + A.n2 + 2 - A.τ1, A.n2 + 2 - A.τ2, 1]
  pr := ![1 - A.k1, A.k1 - A.k2, A.k2]
  pr_nonneg := by
    have := A.h3; have := A.h4; have := A.h5
    intro s; fin_cases s <;> simp <;> linarith
  pr_sum := by rw [Fin.sum_univ_three]; simp
  β := A.β
  δ := A.δ
  δ_pos := A.hδ

/-- The auction with the continuation values under utility `u`. -/
noncomputable def eco (u : ℝ → ℝ) : Economy (Fin (n + 3)) Unit (Fin 3) :=
  (A.wide n).auction u (A.wide n).rule

lemma wide_debt_left (i : Fin n) : (A.wide n).debt (Fin.castAdd 3 i) = -(((n : ℝ) - (i : ℕ)) * A.K) :=
  Fin.append_left (fun i : Fin n => -(((n : ℝ) - (i : ℕ)) * A.K)) _ i

lemma wide_debt_right (j : Fin 3) : (A.wide n).debt (Fin.natAdd n j) = ![0, A.n1, A.n1 + A.n2] j :=
  Fin.append_right (fun i : Fin n => -(((n : ℝ) - (i : ℕ)) * A.K)) _ j

lemma wide_resid (u : ℝ → ℝ) : (A.eco n u).resid = 0 := by
  show (1 - (1 : ℝ)) * 0 = 0; ring

lemma wide_left_neg (i : Fin n) : (A.wide n).debt (Fin.castAdd 3 i) < 0 := by
  rw [wide_debt_left]
  have := mul_pos (one_pos.trans_le (steps_pos i)) A.hK
  linarith

lemma wide_right_nonneg (j : Fin 3) : 0 ≤ (A.wide n).debt (Fin.natAdd n j) := by
  have := A.h1; have := A.h2
  rw [wide_debt_right]; fin_cases j <;> simp <;> linarith

lemma wide_side_left (u : ℝ → ℝ) (i : Fin n) : (A.eco n u).debt (Fin.castAdd 3 i) < (A.eco n u).resid := by
  rw [wide_resid]; exact wide_left_neg A n i

lemma wide_side_right (u : ℝ → ℝ) (j : Fin 3) : (A.eco n u).resid ≤ (A.eco n u).debt (Fin.natAdd n j) := by
  rw [wide_resid]; exact wide_right_nonneg A n j

lemma mem_right_right (u : ℝ → ℝ) (j k : Fin 3) :
    Fin.natAdd n j ∈ (A.eco n u).accept (Fin.natAdd n k) ↔ k ≤ j := by
  rw [accept_issue _ (wide_side_right A n u k)]; simp

lemma mem_left_right (u : ℝ → ℝ) (i : Fin n) (k : Fin 3) :
    Fin.castAdd 3 i ∉ (A.eco n u).accept (Fin.natAdd n k) := by
  rw [accept_issue _ (wide_side_right A n u k)]
  simpa using left_lt_right i k

lemma mem_right_left (u : ℝ → ℝ) (j : Fin 3) (i : Fin n) :
    Fin.natAdd n j ∉ (A.eco n u).accept (Fin.castAdd 3 i) := by
  rw [accept_buyback _ (wide_side_left A n u i)]
  simpa using left_lt_right i j

/-- Sums over the increments executed at a level with debt. -/
lemma sum_right (u : ℝ → ℝ) (j : Fin 3) (F : Fin (n + 3) → ℝ) :
    ∑ k ∈ univ.filter (fun k => Fin.natAdd n j ∈ (A.eco n u).accept k), F k
      = ∑ k : Fin 3, if k ≤ j then F (Fin.natAdd n k) else 0 := by
  rw [sum_filter, Fin.sum_univ_add]
  simp only [mem_right_left A n, mem_right_right A n, ite_false,
    sum_const_zero, zero_add]

/-- Sums over the increments executed at a savings level. -/
lemma sum_left (u : ℝ → ℝ) (i : Fin n) (F : Fin (n + 3) → ℝ) :
    ∑ k ∈ univ.filter (fun k => Fin.castAdd 3 i ∈ (A.eco n u).accept k), F k
      = ∑ k : Fin n, if Fin.castAdd 3 i ∈ (A.eco n u).accept (Fin.castAdd 3 k) then F (Fin.castAdd 3 k)
          else 0 := by
  rw [sum_filter, Fin.sum_univ_add]
  simp only [mem_left_right A n, ite_false, sum_const_zero, add_zero]

lemma wide_quantity (u : ℝ → ℝ) (j : Fin (n + 3)) :
    ∑ k ∈ univ.filter (fun k => j ∈ (A.eco n u).accept k), (A.eco n u).inc k = (A.eco n u).debt j := by
  have := (A.eco n u).market_clears j
  unfold Economy.quantity at this
  rw [this]
  show _ - (1 - (1 : ℝ)) * 0 = _
  ring

lemma wide_inc (u : ℝ → ℝ) : (A.eco n u).inc (Fin.natAdd n 0) = 0 ∧ (A.eco n u).inc (Fin.natAdd n 1) = A.n1 ∧
    (A.eco n u).inc (Fin.natAdd n 2) = A.n2 := by
  have q := fun j => (sum_right A n u j (A.eco n u).inc).symm.trans
    ((wide_quantity A n u _).trans (wide_debt_right A n j))
  have q0 := q 0; have q1 := q 1; have q2 := q 2
  simp [Fin.sum_univ_three] at q0 q1 q2
  refine ⟨q0, by linarith, by linarith⟩

lemma wide_rev_right (u : ℝ → ℝ) (p : Fin (n + 3) → ℝ) (j : Fin 3) :
    (A.eco n u).revenue p (Fin.natAdd n j)
      = ![0, p (Fin.natAdd n 1) * A.n1, p (Fin.natAdd n 1) * A.n1 + p (Fin.natAdd n 2) * A.n2] j := by
  obtain ⟨i0, i1, i2⟩ := wide_inc A n u
  unfold Economy.revenue
  rw [sum_right A n, Fin.sum_univ_three, i0, i1, i2]
  fin_cases j <;> simp

lemma wide_rev_left (u : ℝ → ℝ) (p : Fin (n + 3) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ A.δ) (i : Fin n) :
    -(A.δ * (((n : ℝ) - (i : ℕ)) * A.K)) ≤ (A.eco n u).revenue p (Fin.castAdd 3 i) ∧
      (A.eco n u).revenue p (Fin.castAdd 3 i) ≤ 0 := by
  have q := (sum_left A n u i (A.eco n u).inc).symm.trans
    ((wide_quantity A n u _).trans (wide_debt_left A n i))
  have hn : ∀ k : Fin n, (A.eco n u).inc (Fin.castAdd 3 k) < 0 := fun k =>
    (A.eco n u).inc_neg (wide_side_left A n u k)
  unfold Economy.revenue
  rw [sum_left A n]
  constructor
  · rw [← mul_neg, ← q, mul_sum]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · nlinarith [hn k, (hp (Fin.castAdd 3 k)).2]
    · simp
  · refine sum_nonpos fun k _ => ?_
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (hp _).1 (hn k).le
    · exact le_rfl

lemma wide_rev_left_eq (u : ℝ → ℝ) (p : Fin (n + 3) → ℝ) (hp : ∀ i, p (Fin.castAdd 3 i) = A.δ)
    (i : Fin n) : (A.eco n u).revenue p (Fin.castAdd 3 i) = -(A.δ * (((n : ℝ) - (i : ℕ)) * A.K)) := by
  have q := (sum_left A n u i (A.eco n u).inc).symm.trans
    ((wide_quantity A n u _).trans (wide_debt_left A n i))
  unfold Economy.revenue
  rw [sum_left A n, ← mul_neg, ← q, mul_sum]
  exact sum_congr rfl fun k _ => by rw [hp, mul_ite, mul_zero]

lemma wide_rule_right (s j : Fin 3) : (A.wide n).rule s (Fin.natAdd n j) = decide (j ≤ s) := by
  unfold TwoPeriod.rule
  have := A.h1; have := A.h2; have := A.t1; have := A.t1'; have := A.t2; have := A.t2'
  rw [wide_debt_right]
  congr 1
  fin_cases s <;> fin_cases j <;> simp [wide] <;> linarith

lemma wide_limit_pos (s : Fin 3) : 0 < (A.wide n).y2 s - (A.wide n).out s := by
  have := A.h1; have := A.h2; have := A.t1; have := A.t1'; have := A.t2; have := A.t2'
  fin_cases s <;> simp [wide] <;> linarith

lemma wide_rule_left (s : Fin 3) (i : Fin n) : (A.wide n).rule s (Fin.castAdd 3 i) = true := by
  unfold TwoPeriod.rule
  exact decide_eq_true ((wide_left_neg A n i).le.trans
    (wide_limit_pos A n s).le)

lemma wide_no_tie (s : Fin 3) (j : Fin (n + 3)) : (A.wide n).debt j ≠ (A.wide n).y2 s - (A.wide n).out s := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact ((wide_left_neg A n i).trans
      (wide_limit_pos A n s)).ne
  · have := A.h1; have := A.h2; have := A.t1; have := A.t1'; have := A.t2; have := A.t2'
    rw [wide_debt_right]
    fin_cases s <;> fin_cases i <;> simp [wide] <;> intro h <;> linarith

lemma wide_EQ (u : ℝ → ℝ) (j : Fin (n + 3)) :
    (A.eco n u).EQ j = Fin.append (fun _ : Fin n => (1 : ℝ)) ![1, A.k1, A.k2] j := by
  show ((A.wide n).auction u (A.wide n).rule).EQ j = _
  rw [TwoPeriod.EQ_eq, sum_filter, Fin.sum_univ_three]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [wide_rule_left A n, Fin.append_left, ite_true]
    simp [wide]
  · simp only [wide_rule_right A n, Fin.append_right]
    fin_cases i <;> simp [wide]

/-- Expected consumption of period 2. -/
lemma wide_EV_linear (j : Fin (n + 3)) : (A.eco n fun c => c).EV j
    = Fin.append (fun i : Fin n => A.n1 + A.n2 + 2 + ((n : ℝ) - (i : ℕ)) * A.K)
        ![A.n1 + A.n2 + 2, A.n1 + A.n2 + 2 - (A.k1 * A.n1 + (1 - A.k1) * A.τ1),
          A.n1 + A.n2 + 2 - (A.k1 * A.n1 + (1 - A.k1) * A.τ1) - (A.k2 * A.n2 + (A.k1 - A.k2) * A.τ2)] j := by
  show ∑ s, (A.wide n).pr s * (A.wide n).cons2 (A.wide n).rule s j = _
  unfold TwoPeriod.cons2
  rw [Fin.sum_univ_three]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [wide_rule_left A n, Fin.append_left, ite_true,
      wide_debt_left]
    simp [wide]; ring
  · simp only [wide_rule_right A n, Fin.append_right,
      wide_debt_right]
    fin_cases i <;> simp [wide] <;> ring

/-- The bids of a candidate equilibrium: savings at the price `δ`, the first debt increment at a
price that depends on the share `ρ` of the medium level, the second at `δ k2`. -/
noncomputable def bids (p0 ρ : ℝ) : Fin (n + 3) → ℝ :=
  Fin.append (fun _ : Fin n => A.δ) ![p0, A.δ * (A.k2 + (A.k1 - A.k2) * ρ), A.δ * A.k2]

lemma bids_left (p0 ρ : ℝ) (i : Fin n) : A.bids n p0 ρ (Fin.castAdd 3 i) = A.δ :=
  Fin.append_left _ _ i

lemma bids_right (p0 ρ : ℝ) (j : Fin 3) : A.bids n p0 ρ (Fin.natAdd n j)
    = ![p0, A.δ * (A.k2 + (A.k1 - A.k2) * ρ), A.δ * A.k2] j := Fin.append_right _ _ j

lemma bids_mem {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (n + 3)) :
    0 ≤ A.bids n 0 ρ j ∧ A.bids n 0 ρ j ≤ A.δ := by
  have hδ := A.hδ; have h3 := A.h3; have h4 := A.h4; have h5 := A.h5
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [bids_left]; exact ⟨hδ.le, le_rfl⟩
  · rw [bids_right]
    have a1 := mul_nonneg (sub_nonneg.2 h4.le) hρ.1
    have a2 := mul_le_mul_of_nonneg_left hρ.2 (sub_nonneg.2 h4.le)
    fin_cases i <;> simp <;> constructor! <;> nlinarith

/-- Upper end of the consumption range. -/
noncomputable def top : ℝ := 1 + (A.δ + 1) * (n * A.K + (A.n1 + A.n2)) + 2

lemma cons_eq (u : ℝ → ℝ) (p : Fin (n + 3) → ℝ) (x : Unit) (j : Fin (n + 3)) :
    (A.eco n u).cons p x j = 1 + A.δ * (n * A.K) + (A.eco n u).revenue p j := by
  show 1 + A.δ * (n * A.K) - 0 - 0 + (A.eco n u).revenue p j = _
  ring

lemma cons_range (u : ℝ → ℝ) (p : Fin (n + 3) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ A.δ) (x : Unit)
    (j : Fin (n + 3)) : (A.eco n u).cons p x j ∈ Set.Icc 1 (A.top n) := by
  have hδ := A.hδ; have h1 := A.h1; have h2 := A.h2; have hK := A.hK
  have hnK : 0 ≤ (n : ℝ) * A.K := by positivity
  rw [cons_eq]
  unfold top
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · obtain ⟨a1, a2⟩ := A.wide_rev_left n u p hp i
    have a3 : A.δ * (((n : ℝ) - (i : ℕ)) * A.K) ≤ A.δ * (n * A.K) := by
      have : (0 : ℝ) ≤ (i : ℕ) := by positivity
      gcongr; linarith
    constructor
    · linarith
    · nlinarith
  · have q1 := hp (Fin.natAdd n 1); have q2 := hp (Fin.natAdd n 2)
    have b1 := mul_nonneg q1.1 h1.le
    have b2 := mul_nonneg q2.1 h2.le
    have b3 := mul_le_mul_of_nonneg_right q1.2 h1.le
    have b4 := mul_le_mul_of_nonneg_right q2.2 h2.le
    have b5 := mul_nonneg hδ.le hnK
    rw [wide_rev_right]
    fin_cases i <;> simp <;> constructor! <;> nlinarith

lemma debt_range (j : Fin (n + 3)) :
    -(n * A.K) ≤ (A.wide n).debt j ∧ (A.wide n).debt j ≤ A.n1 + A.n2 := by
  have h1 := A.h1; have h2 := A.h2; have hK := A.hK
  have hnK : 0 ≤ (n : ℝ) * A.K := by positivity
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine ⟨?_, (A.wide_left_neg n i).le.trans (by linarith)⟩
    rw [wide_debt_left]
    have : (0 : ℝ) ≤ (i : ℕ) := by positivity
    nlinarith
  · refine ⟨(neg_nonpos.2 hnK).trans (A.wide_right_nonneg n i), ?_⟩
    rw [wide_debt_right]
    fin_cases i <;> simp <;> linarith

lemma out_range (s : Fin 3) : (A.wide n).out s ∈ Set.Icc 1 (A.n1 + A.n2 + 2) := by
  have := A.h1; have := A.h2; have := A.t1; have := A.t1'; have := A.t2; have := A.t2'
  fin_cases s <;> simp [wide] <;> constructor! <;> linarith

lemma repay_range (s : Fin 3) (j : Fin (n + 3)) :
    (A.wide n).y2 s - (A.wide n).debt j ∈ Set.Icc 2 (A.n1 + A.n2 + 2 + n * A.K) := by
  obtain ⟨a1, a2⟩ := A.debt_range n j
  show A.n1 + A.n2 + 2 - (A.wide n).debt j ∈ _
  constructor <;> linarith

lemma top_ge : A.n1 + A.n2 + 2 + n * A.K ≤ A.top n := by
  have hδ := A.hδ; have h1 := A.h1; have h2 := A.h2; have hK := A.hK
  have hnK : 0 ≤ (n : ℝ) * A.K := by positivity
  unfold top; nlinarith

lemma cons2_range (d : Fin 3 → Fin (n + 3) → Bool) (s : Fin 3) (j : Fin (n + 3)) :
    (A.wide n).cons2 d s j ∈ Set.Icc 1 (A.top n) := by
  have hK := A.hK
  have hnK : 0 ≤ (n : ℝ) * A.K := by positivity
  have ht := A.top_ge n
  unfold TwoPeriod.cons2
  split_ifs
  · have := A.repay_range n s j; exact ⟨by linarith [this.1], this.2.trans ht⟩
  · have := A.out_range n s; exact ⟨this.1, by linarith [this.2]⟩

/-- Values under a utility function close to `c + k` are close to the linear ones. -/
lemma near_val {u : ℝ → ℝ} {k e : ℝ} (hu : ∀ c ∈ Set.Icc 1 (A.top n), |u c - c - k| ≤ e)
    (p : Fin (n + 3) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ A.δ) (j : Fin (n + 3)) :
    |(A.eco n u).val u p () j - (1 + A.β) * k - (A.eco n fun c => c).val (fun c => c) p () j|
      ≤ (1 + A.β) * e := by
  set c := (A.eco n u).cons p () j with hc
  set x := fun s => (A.wide n).cons2 (A.wide n).rule s j with hx
  have e1 : (A.eco n u).val u p () j - (1 + A.β) * k - (A.eco n fun c => c).val (fun c => c) p () j
      = (u c - c - k) + A.β * ∑ s, (A.wide n).pr s * (u (x s) - x s - k) := by
    have h1 : (A.eco n u).val u p () j = u c + A.β * ∑ s, (A.wide n).pr s * u (x s) := rfl
    have h2 : (A.eco n fun c => c).val (fun c => c) p () j
        = c + A.β * ∑ s, (A.wide n).pr s * x s := rfl
    have h3 : ∑ s, (A.wide n).pr s * (u (x s) - x s - k)
        = ∑ s, (A.wide n).pr s * u (x s) - ∑ s, (A.wide n).pr s * x s - k := by
      have h4 := (A.wide n).pr_sum
      calc _ = ∑ s, ((A.wide n).pr s * u (x s) - (A.wide n).pr s * x s - (A.wide n).pr s * k) :=
            sum_congr rfl fun s _ => by ring
        _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, h4, one_mul]
    rw [h1, h2, h3]; ring
  rw [e1]
  have e2 : |∑ s, (A.wide n).pr s * (u (x s) - x s - k)| ≤ e := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s, |(A.wide n).pr s * (u (x s) - x s - k)| ≤ ∑ s, (A.wide n).pr s * e := by
          refine sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_nonneg ((A.wide n).pr_nonneg s)]
          exact mul_le_mul_of_nonneg_left (hu _ (A.cons2_range n _ s j)) ((A.wide n).pr_nonneg s)
      _ = e := by rw [← sum_mul, (A.wide n).pr_sum, one_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos A.hβ]
  have := mul_le_mul_of_nonneg_left e2 A.hβ.le
  have := hu c (A.cons_range n u p hp () j)
  linarith

/-- Under risk neutrality the values are a translate of a fixed vector: savings are worth less the
larger they are, the three other levels have the values `0, t, t + D`. -/
lemma linear_val {t D ρ : ℝ}
    (e1 : A.δ * (A.k2 + (A.k1 - A.k2) * ρ) * A.n1 - A.β * (A.k1 * A.n1 + (1 - A.k1) * A.τ1) = t)
    (e2 : A.δ * A.k2 * A.n2 - A.β * (A.k2 * A.n2 + (A.k1 - A.k2) * A.τ2) = D) (j : Fin (n + 3)) :
    (A.eco n fun c => c).val (fun c => c) (A.bids n 0 ρ) () j
      = Fin.append (fun i : Fin n => -((A.δ - A.β) * (((n : ℝ) - (i : ℕ)) * A.K))) ![0, t, t + D] j
        + (1 + A.δ * (n * A.K) + A.β * (A.n1 + A.n2 + 2)) := by
  show (A.eco n fun c => c).cons (A.bids n 0 ρ) () j + A.β * (A.eco n fun c => c).EV j = _
  rw [cons_eq, wide_EV_linear]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [wide_rev_left_eq A n _ _ (A.bids_left n 0 ρ), Fin.append_left, Fin.append_left]; ring
  · rw [wide_rev_right, bids_right, bids_right, Fin.append_right, Fin.append_right]
    fin_cases i
    · simp
    · simp; linear_combination e1
    · simp; linear_combination e1 + e2

end WideParams

end OR02
