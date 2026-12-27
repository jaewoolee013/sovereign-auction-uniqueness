import OR03ExtraDefs

/-! Two active thresholds. All quotes and payments here are calculated
under the fixed law ν, including its mass at 10. -/
open MeasureTheory
namespace OR03.Full.Extra
open ContinuousDebt
noncomputable section

def profile (c : ℝ) : Profile :=
  ⟨fun b => 32+c-b, vd, fun s b => decide (vd s ≤ 32+c-b),
    fun s b => if vd s ≤ 32+c-b then 1 else 0, rate c, fun x => x⟩

namespace Third
def A (c t : ℝ) : ℝ := (20-c)/(20-min t c)
def I (c x : ℝ) : ℝ := if c < x then 1 else 0
def cash (c b : ℝ) : ℝ := ∫ t in (0:ℝ)..b, rate c t
def cont (c b : ℝ) : ℝ := ((profile c).V 0 b + (profile c).V 1 b)/2
def receipt (c x : ℝ) : ℝ := ((profile c).payout 0 x + (profile c).payout 1 x)/2

variable {c t a : ℝ}

lemma denom (h : a < 10) (t : ℝ) : 0 < 20 - min t a := by
  linarith [min_le_right t a]

lemma aCont (h : a < 10) : Continuous (A a) :=
  continuous_const.div (continuous_const.sub (continuous_id'.min continuous_const))
    (fun t => (denom h t).ne')

lemma aMono (h : a < 10) : Monotone (A a) :=
  fun _ t hxy => div_le_div_of_nonneg_left (by linarith) (denom h t)
    (sub_le_sub_left (min_le_min_right _ hxy) _)

lemma aBound (h : a < 10) (t : ℝ) : 0 ≤ A a t ∧ A a t ≤ 1 :=
  ⟨div_nonneg (by linarith) (denom h t).le, (div_le_one (denom h t)).mpr
    (sub_le_sub_left (min_le_right t a) _)⟩

lemma rateEq (c t : ℝ) : rate c t = 4/5 - 2/5 * A c t - 2/5 * A (c+4) t := rfl

lemma iInt (a : ℝ) : Integrable (I a) ν := by
  have e : I a = (Set.Ioi a).indicator (fun _ => 1) := by
    funext x; simp [I,Set.indicator]
  rw [e]
  exact (integrable_const _).indicator measurableSet_Ioi

lemma tailProb (ha : a ∈ Set.Ico (0:ℝ) 10) :
    ν.real (Set.Ioi a) = (20-a)/20 := by
  have h := int_expect (iInt a)
  rw [show expect (I a) = (20-a)/20 from expect_tail ha.1 ha.2] at h
  have e : I a = (Set.Ioi a).indicator (fun _ => 1) := by
    funext x; simp [I,Set.indicator]
  rw [e, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

lemma hit (ha : a ∈ Set.Ico (0:ℝ) 10) (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    (∫ x in {x | t ≤ x}, I a x ∂ν) = A a t * ν.real {x | t ≤ x} := by
  rcases le_or_gt t a with h|h
  · have e : I a = (Set.Ioi a).indicator (fun _ => 1) := by
      funext x; simp [I,Set.indicator]
    have hi : {x | t ≤ x} ∩ Set.Ioi a = Set.Ioi a :=
      Set.inter_eq_right.mpr (fun _ hx => h.trans (le_of_lt hx))
    rw [e, setIntegral_indicator measurableSet_Ioi, hi, setIntegral_const, smul_eq_mul,
      mul_one, tailProb ha, sale_measure ht, A, min_eq_left h]
    have hp : 0 < 20 - t := by linarith [ht.2]
    field_simp
  · have he : Set.EqOn (I a) (fun _ => 1) {x | t ≤ x} :=
      fun _ hx => ite_eq_left (h.trans_le hx)
    rw [setIntegral_congr_fun (show MeasurableSet {x | t ≤ x} from measurableSet_Ici) he,
      setIntegral_const, smul_eq_mul, mul_one, A, min_eq_right h.le,
      div_self (show 20-a ≠ 0 by linarith [ha.2]), one_mul]

lemma receipt_formula (c x : ℝ) :
    receipt c x = 1 - 1/2 * I c x - 1/2 * I (c+4) x := by
  change ((if 28 ≤ 32+c-x then (1:ℝ) else 0) + (if 32 ≤ 32+c-x then 1 else 0))/2 = _
  unfold I
  split_ifs <;> linarith

variable (hc : c ∈ Set.Icc (4:ℝ) (43/10))
include hc
lemma thresholds : c ∈ Set.Ico (0:ℝ) 10 ∧ c+4 ∈ Set.Ico (0:ℝ) 10 := by
  obtain ⟨a,b⟩ := hc
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma continuousRate : Continuous (rate c) :=
  (continuous_const.sub (continuous_const.mul (aCont (thresholds hc).1.2))).sub
    (continuous_const.mul (aCont (thresholds hc).2.2))

lemma antiRate : Antitone (rate c) := by
  intro u v huv
  rw [rateEq,rateEq]
  linarith [aMono (thresholds hc).1.2 huv,aMono (thresholds hc).2.2 huv]

lemma rateBounds (t : ℝ) : 0 ≤ rate c t ∧ rate c t ≤ 4/5 := by
  obtain ⟨a,b⟩ := aBound (thresholds hc).1.2 t
  obtain ⟨e,f⟩ := aBound (thresholds hc).2.2 t
  rw [rateEq]; constructor <;> linarith

lemma zeroProfit (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    rate c t * ν.real {x | t ≤ x} = 4/5 * ∫ x in {x | t ≤ x}, receipt c x ∂ν := by
  have h1 : IntegrableOn (fun _ => (1:ℝ)) {x | t ≤ x} ν := (integrable_const _).integrableOn
  have h2 : IntegrableOn (fun x => 1/2 * I c x) {x | t ≤ x} ν :=
    ((iInt c).const_mul _).integrableOn
  have h3 : IntegrableOn (fun x => 1/2 * I (c+4) x) {x | t ≤ x} ν :=
    ((iInt (c+4)).const_mul _).integrableOn
  simp_rw [receipt_formula]
  rw [integral_sub (f:=fun x => 1 - 1/2 * I c x) (h1.sub h2) h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul, hit (thresholds hc).1 ht, hit (thresholds hc).2 ht, rateEq]
  ring

lemma defaultRate : nextDefault (profile c) = (18-c)/20 := by
  have h0 : {x | (profile c).rule 0 ((profile c).issue x) = false} = Set.Ioi (c+4) := by
    ext x
    change decide ((28:ℝ) ≤ 32+c-x) = false ↔ _
    rw [decide_eq_false_iff_not]
    simp only [Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have h1 : {x | (profile c).rule 1 ((profile c).issue x) = false} = Set.Ioi c := by
    ext x
    change decide ((32:ℝ) ≤ 32+c-x) = false ↔ _
    rw [decide_eq_false_iff_not]
    simp only [Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [nextDefault,h0,h1,tailProb (thresholds hc).1,tailProb (thresholds hc).2]
  ring

end Third

lemma zeroTail {c t : ℝ} (hc : c ∈ Set.Icc (4:ℝ) (43/10)) (ht : c+4 ≤ t) :
    rate c t = 0 := by
  rw [rate,min_eq_right (show c ≤ t by linarith),min_eq_right ht,
    div_self (by linarith [hc.2]),div_self (by linarith [hc.2])]
  ring
end
end OR03.Full.Extra
