import OR03LimitPrice
import OR03GridFull

/-! Uniform convergence of actual, pay-as-bid cash, for any clearing of
the finite book (including rationing at tied prices). -/
open OR02 MeasureTheory Finset
namespace OR03.Full.ContinuousDebt
noncomputable section

lemma cell_error {a b p e : ℝ} (hab : a ≤ b) (high : Bool)
    (hu : ∀ t ∈ Set.Ioo a b, |p - q high t| ≤ e) :
    |p * (b-a) - (rev high b - rev high a)| ≤ e * (b-a) := by
  have hi := (q_cont high).intervalIntegrable (μ:=volume) a b
  have he : rev high a + (∫ t in a..b, q high t) = rev high b :=
    intervalIntegral.integral_add_adjacent_intervals ((q_cont high).intervalIntegrable _ _) hi
  have lo := intervalIntegral.integral_mono_on_of_le_Ioo hab (intervalIntegrable_const (c:=p-e))
    hi (fun x hx => by linarith [(abs_le.mp (hu x hx)).2])
  have up := intervalIntegral.integral_mono_on_of_le_Ioo hab hi (intervalIntegrable_const (c:=p+e))
    (fun x hx => by linarith [(abs_le.mp (hu x hx)).1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo up
  rw [abs_le]; constructor <;> linarith

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {k h : ℝ} {high : Bool}

include hB in
lemma flat_step (j : Fin (n+1)) {t : ℝ} (ha : B j.castSucc < t) (hb : t ≤ B j.succ) :
    txn B (w B) k t = txn B (w B) k (B j.succ) := by
  have h : univ.filter (fun i => t ≤ B i) = univ.filter (fun i => B j.succ ≤ B i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun he => ?_, fun he => hb.trans he⟩
    have hl : j.castSucc < i := hB.lt_iff_lt.mp (ha.trans_le he)
    exact hB.monotone (show j.succ ≤ i from hl)
  unfold txn
  rw [h]

def Near (B : Fin (n+2) → ℝ) (k h : ℝ) (high : Bool) : Prop :=
  ∀ t ∈ Set.Ioc (0:ℝ) 10, |txn B (w B) k t - q high t| ≤ 9/25*h

include hB h0 hT

lemma near_pair {H L : ℝ} (mesh : Limit.MeshLE (Set.range B) h)
    (hs : 0 ≤ h ∧ h ≤ 1/20) (hH : 42 ≤ H) (hL : |L-40| ≤ 7*h) :
    Near B H h true ∧ Near B L h false := by
  refine ⟨fun t ht => ?_, fun t ht => (uniform_quotes hB h0 hT mesh hs hH hL ht).2.1⟩
  rw [price_high hB h0 hT hH ht.2, sub_self, abs_zero]
  linarith [hs.1]

/-- The error for a fixed grid quantity b is at most b times the unit price error.
This is about bids actually accepted, not a numerical quadrature convention. -/
theorem pays_approx {L : Type*} [Fintype L] (bk : Book L)
    (quoted : ∀ t ∈ Set.Ioc (0:ℝ) 10, bk.IsPriceAt t (txn B (w B) k t))
    (hp : Near B k h high) (i : Fin (n+2)) (f : L → ℝ) (c : ℝ)
    (clear : bk.Clears (B i) f c) :
    |bk.pays f - rev high (B i)| ≤ 9/25*h * B i := by
  induction i using Fin.induction generalizing f c with
  | zero =>
    have hz : ∀ l, f l = 0 := by
      have hs : ∑ l, f l = 0 := clear.sum_eq.trans h0
      exact fun l => (sum_eq_zero_iff_of_nonneg fun l _ => clear.nonneg l).mp hs l (mem_univ l)
    simp [Book.pays, hz, h0, rev_zero]
  | succ j ih =>
    have hd := hB (Fin.castSucc_lt_succ (i:=j))
    have hmin := FiniteDebt.bounds_zero hB h0 j.castSucc
    have hmax := FiniteDebt.bounds_ten hB hT j.succ
    have hc := quoted 10 (by norm_num)
    obtain ⟨f',c',cl⟩ := Book.exists_clears (B:=bk) hmin
      (hd.le.trans (hmax.trans (hc.2.trans (Book.atLeast_le_total _))))
    have hind := ih f' c' cl
    have hflat : ∀ t, B j.castSucc < t → t ≤ B j.succ →
        bk.IsPriceAt t (txn B (w B) k (B j.succ)) := by
      intro t ha hb
      rw [← flat_step hB j ha hb]
      exact quoted t ⟨hmin.trans_lt ha,hb.trans hmax⟩
    have gain := Book.pays_step clear.toPriority cl.toPriority hd.le hflat
    have er := cell_error (p:=txn B (w B) k (B j.succ)) (e:=9/25*h) hd.le high
      (fun t ht => by
        rw [← flat_step hB j ht.1 ht.2.le]
        exact hp t ⟨hmin.trans_lt ht.1,ht.2.le.trans hmax⟩)
    obtain ⟨a,b⟩ := abs_le.mp hind
    obtain ⟨d',e⟩ := abs_le.mp er
    rw [abs_le]
    constructor <;> linarith only [a,b,d',e,gain]

/-- The target x actually results in a sale of z B x. Its cash is compared
with the continuous market proceeds at x, not only at the rounded quantity. -/
theorem cash_approx {L : Type*} [Fintype L] {bk : Quotes L} {o : Outcome (Fin (n+2)) L}
    {s : Fin 2} {i : Fin (n+2)}
    (quoted : ∀ t ∈ Set.Ioc (0:ℝ) 10, bk.bid.IsPriceAt t (txn B (w B) k t))
    (hp : Near B k h high) (hy : Approx (z B) h)
    (hf : Feasible (stage B hB k s i) bk o)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) (ho : o.debt = idx B x) :
    |cash bk o - rev high x| ≤ 22/5*h := by
  have hr : (stage B hB k s i).resid = 0 := one_resid (by rfl)
  rcases hf with ⟨_,hc,hz⟩ | ⟨hd,_⟩
  · rw [hr, sub_zero, ho] at hc
    have eq : cash bk o = bk.bid.pays o.sold := by simp [cash, Book.pays, hz]
    rw [eq]
    have he : |bk.bid.pays o.sold - rev high (z B x)| ≤ 9/25*h * z B x :=
      pays_approx hB h0 hT bk.bid quoted hp (idx B x) o.sold o.price hc
    obtain ⟨_,hl,hd⟩ := hy.floor x hx
    obtain ⟨a,b⟩ := rev_bounds high hl
    have hm := mul_le_mul_of_nonneg_left (hl.trans hx.2) hy.size.1
    rw [abs_le] at he ⊢
    constructor <;> linarith [hy.size.1]
  · rw [hr] at hd
    exact (not_lt.mpr (FiniteDebt.bounds_zero hB h0 _) hd).elim

end
end OR03.Full.ContinuousDebt
