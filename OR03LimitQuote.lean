import OR03LimitExpect

/-! Continuous, ordered discriminatory bids in the fixed full-support example.
Every real unit in (0,10] trades with positive probability, including unit 10.
Beyond 8 the price is flat. The price below 8 varies with selection. -/
open MeasureTheory
namespace OR03.Full.ContinuousDebt
noncomputable section

def K (high : Bool) : ℝ := if high then 4417/100 else 40

def q (high : Bool) (t : ℝ) : ℝ :=
  if high then 4/5 else 4/5 - (24/5)/(20-min t 8)

def rev (high : Bool) (b : ℝ) : ℝ := ∫ t in (0:ℝ)..b, q high t

def R (high : Bool) (b : ℝ) : ℝ := K high - b

def d (high : Bool) (s : Fin 2) (b : ℝ) : Bool := decide (vd s ≤ R high b)

def V (high : Bool) (s : Fin 2) (b : ℝ) : ℝ := if d high s b then R high b else vd s

def future (high : Bool) (b : ℝ) : ℝ := (V high 0 b + V high 1 b)/2

def Q (high : Bool) (s : Fin 2) (b : ℝ) : ℝ := if d high s b then 1 else 0

def bond (high : Bool) (b : ℝ) : ℝ := (Q high 0 b + Q high 1 b)/2

def sale (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

def payout (high : Bool) (t x : ℝ) : ℝ := if t ≤ x then bond high x else 0

lemma denom (t : ℝ) : 0 < 20 - min t 8 := by linarith [min_le_right t (8:ℝ)]

lemma q_cont (high : Bool) : Continuous (q high) := by
  cases high
  · exact continuous_const.sub (continuous_const.div
      (continuous_const.sub (continuous_id'.min continuous_const)) (fun t => (denom t).ne'))
  · exact continuous_const

lemma q_anti (high : Bool) : Antitone (q high) := by
  intro a b h
  cases high
  · exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (denom b)
      (sub_le_sub_left (min_le_min_right 8 h) _)) _
  · exact le_rfl

lemma q_bounds (high : Bool) (t : ℝ) : 2/5 ≤ q high t ∧ q high t ≤ 4/5 := by
  cases high
  · have h : (24/5) / (20 - min t 8) ≤ 2/5 := by
      rw [div_le_iff₀ (denom t)]; linarith [min_le_right t (8:ℝ)]
    simp only [q, Bool.false_eq_true, ite_false]
    constructor <;> linarith [div_pos (show (0:ℝ) < 24/5 by norm_num) (denom t)]
  · norm_num [q]

lemma q_low (t : ℝ) (h : 8 ≤ t) : q false t = 2/5 := by
  norm_num [q, min_eq_right h]

lemma bond_formula (high : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) :
    bond high x = if high then 1 else if 8 < x then 1/2 else 1 := by
  have h := hx.2
  cases high <;> norm_num [bond, Q, d, R, K, vd] <;> split_ifs <;> linarith

lemma sale_integrable (t : ℝ) : IntervalIntegrable (sale t) volume 0 10 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  have e : sale t = (Set.Ici t).indicator (fun _ => 1) := by
    funext x; simp [sale, Set.indicator]
  rw [e]
  exact IntegrableOn.indicator (by exact integrableOn_const) measurableSet_Ici

lemma sale_expect {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    expect (sale t) = (20 - t)/20 := by
  have e : sale t = (Set.Ici t).indicator (fun _ => 1) := by
    funext x; simp [sale, Set.indicator]
  have inter : Set.Ioc (0:ℝ) 10 ∩ Set.Ici t = Set.Icc t 10 := by
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans_le h.1, h.2⟩, h.1⟩⟩
  unfold expect
  rw [e, Set.indicator_of_mem (show (10:ℝ) ∈ Set.Ici t from ht.2),
    intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ici, inter,
    setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ht.2), smul_eq_mul]
  ring

lemma payout_hi {t x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) : payout true t x = sale t x := by
  simp [payout, sale, bond_formula true hx]

lemma payout_lo1 {t x : ℝ} (ht : t ≤ 8) (hx : x ∈ Set.Icc (0:ℝ) 10) :
    payout false t x = sale t x - 1/2 * (if 8 < x then 1 else 0) := by
  simp only [payout, sale, bond_formula false hx, Bool.false_eq_true, ite_false]
  split_ifs <;> linarith

lemma payout_lo2 {t x : ℝ} (ht : 8 < t) (hx : x ∈ Set.Icc (0:ℝ) 10) :
    payout false t x = 1/2 * sale t x := by
  simp only [payout, sale, bond_formula false hx, Bool.false_eq_true, ite_false]
  split_ifs <;> linarith

lemma over_integrable : IntervalIntegrable (fun x : ℝ => if 8 < x then (1:ℝ) else 0)
    volume 0 10 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  have e : (fun x : ℝ => if 8 < x then (1:ℝ) else 0) =
      (Set.Ioi (8:ℝ)).indicator (fun _ => 1) := by
    funext x; simp [Set.indicator]
  rw [e]
  exact IntegrableOn.indicator (by exact integrableOn_const) measurableSet_Ioi

lemma payout_integrable (high : Bool) (t : ℝ) :
    IntervalIntegrable (payout high t) volume 0 10 := by
  have sub : Set.uIoc (0:ℝ) 10 ⊆ Set.Icc (0:ℝ) 10 := by
    rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self
  cases high
  · rcases le_or_gt t 8 with h|h
    · exact IntervalIntegrable.congr (fun _ hx => (payout_lo1 h (sub hx)).symm)
        ((sale_integrable t).sub (over_integrable.const_mul _))
    · exact IntervalIntegrable.congr (fun _ hx => (payout_lo2 h (sub hx)).symm)
        ((sale_integrable t).const_mul _)
  · exact IntervalIntegrable.congr (fun _ hx => (payout_hi (t := t) (sub hx)).symm)
      (sale_integrable t)

lemma zeroProfit (high : Bool) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    q high t * expect (sale t) = 4/5 * expect (payout high t) := by
  cases high
  · rcases le_or_gt t 8 with h|h
    · have e := expect_congr (f := payout false t)
        (g := fun x => sale t x - 1/2 * (if 8 < x then 1 else 0))
        (fun _ hx => payout_lo1 h hx)
      rw [e, expect_sub (sale_integrable t) (over_integrable.const_mul _), expect_const_mul,
        expect_tail (c:=8) (by norm_num) (by norm_num), sale_expect ht]
      simp only [q, Bool.false_eq_true, ite_false, min_eq_left h]
      have hp : 0 < 20 - t := by linarith
      field_simp
      ring
    · have e := expect_congr (f := payout false t) (g := fun x => 1/2 * sale t x)
        (fun _ hx => payout_lo2 h hx)
      rw [e, expect_const_mul, q_low t h.le]
      ring
  · rw [expect_congr (f := payout true t) (g := sale t) (fun _ hx => payout_hi hx)]
    rfl

end
end OR03.Full.ContinuousDebt
