import OR03LimitFull
import OR03Roots

/-! A uniform bound for the survival functions of the actual issues and of
the event of default. The atom at 10 must not be dropped in the upper tail. -/
open MeasureTheory Finset
namespace OR03.Full.ContinuousDebt
noncomputable section

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {t c h : ℝ}

def sold (B : Fin (n+2) → ℝ) (t : ℝ) : ℝ :=
  expect (fun x => sale t (z B x))

def risky (B : Fin (n+2) → ℝ) (c : ℝ) : ℝ :=
  expect (fun x => if c < z B x then 1 else 0)

lemma sold_sum (B : Fin (n+2) → ℝ) (t : ℝ) :
    sold B t = ∑ j ∈ univ.filter (fun j => t ≤ B j), w B j := by
  rw [sold, expect_floor B (sale t), sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp [sale]

lemma risky_sum (B : Fin (n+2) → ℝ) (c : ℝ) :
    risky B c = ∑ j ∈ univ.filter (fun j => c < B j), w B j := by
  rw [risky, expect_floor B (fun x => if c < x then 1 else 0), sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp

include hB h0 hT in
lemma sold_half (ht : t ≤ 10) : 1/2 ≤ sold B t := by
  rw [sold_sum, ← w_top hB h0 hT]
  exact single_le_sum (f:=w B) (fun i _ => (w_pos hB h0 hT i).le)
    (mem_filter.mpr ⟨mem_univ _, by rw [hT]; exact ht⟩)

include hB h0 hT in
lemma sold_bound (hy : Approx (z B) h) (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    (20-t)/20 - h/20 ≤ sold B t ∧ sold B t ≤ (20-t)/20 := by
  have hi := (int_iff _).mp (int_floor B (sale t))
  constructor
  · by_cases hv : t + h ≤ 10
    · have he : expect (sale (t+h)) ≤ sold B t := by
        apply expect_mono (sale_integrable (t+h)) hi
        intro x hx
        have hz := (hy.floor x hx).2.2
        simp only [sale]; split_ifs <;> linarith
      rw [sale_expect ⟨add_pos_of_pos_of_nonneg ht.1 hy.size.1, hv⟩] at he
      linarith
    · linarith [sold_half hB h0 hT ht.2]
  · rw [← sale_expect ht]
    apply expect_mono hi (sale_integrable t)
    intro x hx
    have hz := (hy.floor x hx).2.1
    simp only [sale]; split_ifs <;> linarith

lemma risky_bound (hy : Approx (z B) h) (hc : |c - 8| ≤ 7*h) :
    |risky B c - 3/5| ≤ 2/5*h := by
  obtain ⟨u,v⟩ := abs_le.mp hc
  have hp : 0 ≤ c := by linarith [hy.size.2]
  have hj : c+h < 10 := by linarith [hy.size.2]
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

lemma joint_bound {d d' r r' e : ℝ} (hd : |d-d'| ≤ e) (hr : |r-r'| ≤ e) :
    |min d r - min d' r'| ≤ e := by
  obtain ⟨dl,du⟩ := abs_le.mp hd
  obtain ⟨rl,ru⟩ := abs_le.mp hr
  rw [abs_le]
  rcases le_total d r with h|h <;> rcases le_total d' r' with g|g <;>
    simp only [min_def] <;> split_ifs <;> constructor <;> linarith

include hB h0 hT in
lemma mass_order {u : Fin (n+2) → Prop} [DecidablePred u]
    {v : Fin (n+2) → Prop} [DecidablePred v] (hp : ∀ j, u j → v j) :
    ∑ j ∈ univ.filter u, w B j ≤ ∑ j ∈ univ.filter v, w B j := by
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_filter.mpr ⟨mem_univ _, hp j (mem_filter.mp hj).2⟩)
    (fun j _ _ => (w_pos hB h0 hT j).le)

include hB h0 hT in
lemma price_mass (k : ℝ) (ht : t ≤ 10) :
    txn B (w B) k t * sold B t =
      4/5 * sold B t - 2/5 * min (sold B t) (risky B (k-32)) := by
  have hd : 0 < sold B t := lt_of_lt_of_le (by norm_num) (sold_half hB h0 hT ht)
  rw [sold_sum] at hd
  rw [sold_sum, risky_sum, txn, OR01.avg, div_mul_cancel₀ _ hd.ne']
  rcases le_or_gt t (k-32) with h|h
  · rw [min_eq_right (mass_order hB h0 hT (u:=fun j => k - 32 < B j)
      (v:=fun j => t ≤ B j) (fun _ hj => h.trans hj.le)),
      mul_sum, mul_sum, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> linarith
  · rw [min_eq_left (mass_order hB h0 hT (u:=fun j => t ≤ B j)
      (v:=fun j => k - 32 < B j) (fun _ hj => h.trans_le hj)),
      mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (h.trans_le (mem_filter.mp hj).2)]
    ring

end
end OR03.Full.ContinuousDebt
