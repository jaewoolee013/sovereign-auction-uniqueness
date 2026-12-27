import OR03ExtraRoot
open Finset MeasureTheory Set
namespace OR03.Full.Extra
open ContinuousDebt
noncomputable section
variable {n : ℕ} {B : Fin (n+2) → ℝ} {t h a c : ℝ}

lemma risk_err {a : ℝ} (ha : a ∈ Icc (4:ℝ) (83/10)) (hy : Approx (z B) h) (hc : |c - a| ≤ 7*h) :
    |risky B c - (20-a)/20| ≤ 2/5*h := by
  obtain ⟨u,v⟩ := abs_le.mp hc
  have hp : 0 ≤ c := by linarith [hy.size.2,ha.1,ha.2]
  have hj : c+h < 10 := by linarith [hy.size.2,ha.1,ha.2]
  have hi := (int_iff _).mp (int_floor B (fun x => if c < x then 1 else 0))
  have hj' (r : ℝ) : IntervalIntegrable (fun x => if r < x then (1:ℝ) else 0) volume 0 10 := by
    apply ii; intro a b hab; dsimp; split_ifs <;> linarith
  have lo : expect (fun x => if c+h < x then 1 else 0) ≤ risky B c := by
    apply expect_mono (hj' _) hi
    intro x hx
    have hz := (hy.floor x hx).2.2
    split_ifs <;> linarith
  have up : risky B c ≤ expect (fun x => if c < x then 1 else 0) := by
    apply expect_mono hi (hj' _)
    intro x hx
    have hz := (hy.floor x hx).2.1
    split_ifs <;> linarith
  rw [expect_tail (add_nonneg hp hy.size.1) hj] at lo
  rw [expect_tail hp (by linarith [hy.size.1])] at up
  rw [abs_le]
  constructor <;> linarith [hy.size.1]

def part (a t : ℝ) := 4/5 - 2/5*((20-a)/(20-min t a))

lemma part_bounds (ha : a ∈ Icc (4:ℝ) (83/10)) (ht : t ∈ Ioc (0:ℝ) 10) :
    2/5 ≤ part a t ∧ part a t ≤ 4/5-117/500 := by
  have p : 0 < 20-min t a := by linarith [min_le_right t a,ha.2]
  have m : 0 ≤ min t a := le_min ht.1.le (by linarith [ha.1])
  have u : (20-a)/(20-min t a) ≤ 1 := (div_le_iff₀ p).mpr (by linarith [min_le_right t a])
  have l : 117/200 ≤ (20-a)/(20-min t a) := (le_div_iff₀ p).mpr (by linarith [ha.2])
  unfold part
  constructor <;> linarith

lemma part_mass (ha : a ∈ Icc (4:ℝ) (83/10)) (ht : t ∈ Ioc (0:ℝ) 10) :
    part a t * ((20-t)/20) =
      4/5 * ((20-t)/20) - 2/5 * min ((20-t)/20) ((20-a)/20) := by
  unfold part
  rcases le_total t a with x|x
  · rw [min_eq_left x,min_eq_right (by linarith : (20-a)/20 ≤ (20-t)/20)]
    have hp : 0 < 20-t := by linarith [ht.2]
    field_simp
  · rw [min_eq_right x,min_eq_left (by linarith : (20-t)/20 ≤ (20-a)/20),
        div_self (by linarith [ha.2] : 20-a ≠ 0)]
    ring

lemma rate_gap (ha : a ∈ Icc (4:ℝ) (43/10)) (ht : t ∈ Ioc (0:ℝ) 10) :
    117/500 ≤ q false t - rate a t := by
  have ub := (part_bounds (a:=a+4) ⟨by linarith [ha.1],by linarith [ha.2]⟩ ht).2
  have h : part a t ≤ q false t := by
    have e := part_mass (show a ∈ Icc (4:ℝ) (83/10) from ⟨ha.1,by linarith [ha.2]⟩) ht
    have f := continuum_mass ht
    have u : min ((20-t)/20) (3/5) ≤ min ((20-t)/20) ((20-a)/20) :=
      min_le_min le_rfl (by linarith [ha.2])
    exact le_of_mul_le_mul_right (by linarith) (show 0 < (20-t)/20 by linarith [ht.2])
  unfold part at ub h
  unfold rate
  linarith

variable (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10)
include hB h0 hT

lemma one_error (hy : Approx (z B) h) (ha : a ∈ Icc (4:ℝ) (83/10))
    (hc : |c-a| ≤ 6*h) (ht : t ∈ Ioc (0:ℝ) 10) :
    |txn B (w B) (32+c) t - part a t| ≤ 9/25*h := by
  obtain ⟨lo,up⟩ := sold_bound hB h0 hT hy ht
  have hd : |sold B t - (20-t)/20| ≤ 2/5*h := by
    rw [abs_le]; constructor <;> linarith [hy.size.1]
  have r := risk_err ha hy (c:=32+c-32) (by rw [add_sub_cancel_left]; linarith [hy.size.1])
  have hu := part_bounds ha ht
  exact price_stability (sold_half hB h0 hT ht.2) lo up ⟨hu.1,by linarith [hu.2]⟩
    (joint_bound hd r) (price_mass hB h0 hT _ ht.2) (part_mass ha ht)

lemma split_bid (c : ℝ) (ht : t ≤ 10) :
    bid B c t = txn B (w B) (32+c) t + txn B (w B) (32+(c+4)) t - 4/5 := by
  have hd : 0 < sold B t := by linarith [sold_half hB h0 hT ht]
  rw [sold_sum] at hd
  unfold bid txn OR01.avg
  apply mul_right_cancel₀ hd.ne'
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne', mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [unitPay,add_sub_cancel_left]
  split_ifs <;> ring

theorem bid_error (hy : Approx (z B) h) (ha : a ∈ Icc (4:ℝ) (43/10))
    (hc : |c-a| ≤ 6*h) (ht : t ∈ Ioc (0:ℝ) 10) :
    |bid B c t - rate a t| ≤ 18/25*h := by
  have l := abs_le.mp (one_error hB h0 hT hy ⟨ha.1,by linarith [ha.2]⟩ hc ht)
  have r := abs_le.mp (one_error hB h0 hT hy (c:=c+4) (a:=a+4)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩ (by rwa [add_sub_add_right_eq_sub]) ht)
  rw [split_bid hB h0 hT _ ht.2,abs_le]
  unfold part at l r
  unfold rate
  constructor <;> linarith [l.1,l.2,r.1,r.2]

omit hB h0 hT in
lemma split_next (B : Fin (n+2) → ℝ) (c : ℝ) :
    next B (32+c) = (risky B c + risky B (c+4))/2 := by
  unfold next risky
  rw [expect_floor B (fun x => if c < x then 1 else 0),
    expect_floor B (fun x => if c+4 < x then 1 else 0),← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e0 : action B (32+c) 0 j = true ↔ ¬ c+4 < B j := by
    change decide ((28:ℝ) ≤ 32+c - B j) = true ↔ _
    rw [decide_eq_true_eq,not_lt]
    constructor <;> intro l <;> linarith
  have e1 : action B (32+c) 1 j = true ↔ ¬ c < B j := by
    change decide ((32:ℝ) ≤ 32+c - B j) = true ↔ _
    rw [decide_eq_true_eq,not_lt]
    constructor <;> intro l <;> linarith
  simp only [e0,e1,ite_not]
  ring

omit hB h0 hT in
theorem risk_error (hy : Approx (z B) h) (ha : a ∈ Icc (4:ℝ) (43/10))
    (hc : |c-a| ≤ 6*h) :
    |next B (32+c) - (18-a)/20| ≤ 2/5*h := by
  have lo := abs_le.mp (risk_err (a:=a) ⟨ha.1,by linarith [ha.2]⟩ hy
    (c:=c) (by linarith [hy.size.1]))
  have hi := abs_le.mp (risk_err (a:=a+4) ⟨by linarith [ha.1],by linarith [ha.2]⟩ hy
    (c:=c+4) (by rw [add_sub_add_right_eq_sub]; linarith [hy.size.1]))
  rw [split_next,abs_le]
  constructor <;> linarith [lo.1,lo.2,hi.1,hi.2]

end
end OR03.Full.Extra
