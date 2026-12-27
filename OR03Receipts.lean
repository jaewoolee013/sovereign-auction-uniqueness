import OR03Three
import OR03LimitSync
/-! Cash receipts of the third equilibrium. The two positive-price estimates
in OR03LimitCash are adapted to the book with a free tail. -/
open OR02 MeasureTheory Finset
namespace OR03.Full.Extra.Transfers
open ContinuousDebt
noncomputable section
lemma cell_error {a b p e : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Set.Ioo a b, |p - rate cut t| ≤ e) :
    |p * (b-a) - (Third.cash cut b - Third.cash cut a)| ≤ e * (b-a) := by
  have hi := (Third.continuousRate cut_eq.1).intervalIntegrable (μ:=volume) a b
  have he : Third.cash cut a + (∫ t in a..b, rate cut t) = Third.cash cut b :=
    intervalIntegral.integral_add_adjacent_intervals ((Third.continuousRate cut_eq.1).intervalIntegrable _ _) hi
  have lo := intervalIntegral.integral_mono_on_of_le_Ioo hab (intervalIntegrable_const (c:=p-e))
    hi (fun x hx => by linarith [(abs_le.mp (hu x hx)).2])
  have up := intervalIntegral.integral_mono_on_of_le_Ioo hab hi (intervalIntegrable_const (c:=p+e))
    (fun x hx => by linarith [(abs_le.mp (hu x hx)).1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo up
  rw [abs_le]; constructor <;> linarith

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {c h : ℝ}

include hB in
lemma flat_step (j : Fin (n+1)) {t : ℝ} (ha : B j.castSucc < t) (hb : t ≤ B j.succ) :
    bid B c t = bid B c (B j.succ) := by
  have h : univ.filter (fun i => t ≤ B i) = univ.filter (fun i => B j.succ ≤ B i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun he => ?_, fun he => hb.trans he⟩
    have hl : j.castSucc < i := hB.lt_iff_lt.mp (ha.trans_le he)
    exact hB.monotone (show j.succ ≤ i from hl)
  unfold bid
  rw [h]

include hB h0 hT

/-- The error for a fixed grid quantity b is at most b times the unit price error.
This is about bids actually accepted, not a numerical quadrature convention. -/
theorem pays_approx {L : Type*} [Fintype L] (bk : Book L)
    (quoted : ∀ t ∈ Set.Ioc (0:ℝ) 10, bk.IsPriceAt t (bid B c t))
    (hp : ∀ t ∈ Set.Ioc (0:ℝ) 10, |bid B c t - rate cut t| ≤ 18/25*h) (i : Fin (n+2)) (f : L → ℝ) (pr : ℝ)
    (clear : bk.Clears (B i) f pr) :
    |bk.pays f - Third.cash cut (B i)| ≤ 18/25*h * B i := by
  induction i using Fin.induction generalizing f pr with
  | zero =>
    have hz : ∀ l, f l = 0 := by
      have hs : ∑ l, f l = 0 := clear.sum_eq.trans h0
      exact fun l => (sum_eq_zero_iff_of_nonneg fun l _ => clear.nonneg l).mp hs l (mem_univ l)
    simp [Book.pays, hz, h0, Third.cash_zero]
  | succ j ih =>
    have hd := hB (Fin.castSucc_lt_succ (i:=j))
    have hmin := FiniteDebt.bounds_zero hB h0 j.castSucc
    have hmax := FiniteDebt.bounds_ten hB hT j.succ
    have hc := quoted 10 (by norm_num)
    obtain ⟨f',c',cl⟩ := Book.exists_clears (B:=bk) hmin
      (hd.le.trans (hmax.trans (hc.2.trans (Book.atLeast_le_total _))))
    have hind := ih f' c' cl
    have hflat : ∀ t, B j.castSucc < t → t ≤ B j.succ →
        bk.IsPriceAt t (bid B c (B j.succ)) := by
      intro t ha hb
      rw [← flat_step hB j ha hb]
      exact quoted t ⟨hmin.trans_lt ha,hb.trans hmax⟩
    have gain := Book.pays_step clear.toPriority cl.toPriority hd.le hflat
    have er := cell_error (p:=bid B c (B j.succ)) (e:=18/25*h) hd.le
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
    (quoted : ∀ t ∈ Set.Ioc (0:ℝ) 10, bk.bid.IsPriceAt t (bid B c t))
    (hp : ∀ t ∈ Set.Ioc (0:ℝ) 10, |bid B c t - rate cut t| ≤ 18/25*h) (hy : Approx (z B) h)
    (hf : Feasible (stage B hB (32+c) s i) bk o)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 10) (ho : o.debt = idx B x) :
    |cash bk o - Third.cash cut x| ≤ 8*h := by
  have hr : (stage B hB (32+c) s i).resid = 0 := one_resid (by rfl)
  rcases hf with ⟨_,hc,hz⟩ | ⟨hd,_⟩
  · rw [hr, sub_zero, ho] at hc
    have eq : cash bk o = bk.bid.pays o.sold := by simp [cash, Book.pays, hz]
    rw [eq]
    have he : |bk.bid.pays o.sold - Third.cash cut (z B x)| ≤ 18/25*h * z B x :=
      pays_approx hB h0 hT bk.bid quoted hp (idx B x) o.sold o.price hc
    obtain ⟨_,hl,hd⟩ := hy.floor x hx
    obtain ⟨a,b⟩ := Third.rev_bounds cut_eq.1 hl
    have hm := mul_le_mul_of_nonneg_left (hl.trans hx.2) hy.size.1
    rw [abs_le] at he ⊢
    constructor <;> linarith [hy.size.1]
  · rw [hr] at hd
    exact (not_lt.mpr (FiniteDebt.bounds_zero hB h0 _) hd).elim

/-- Take the actual equilibrium books in the third branch, including its zero price
region. The error bound holds at every target, including the atom at ten. -/
theorem realized {H L : ℝ} (mesh : Limit.MeshLE (Set.range B) h)
    (hs : 0 ≤ h ∧ h ≤ 1/20) (p : Three B hB cut h H L c) :
    ∃ (book : Fin 2 → Fin (n+2) → Quotes (Fin (n+2)))
      (out : Fin 2 → Fin (n+2) → Unit → (Fin (n+2) → ℝ) → Outcome (Fin (n+2)) (Fin (n+2))),
      (FiniteDebt.economy B hB).Markov cost (targetLaw B) id (value B (32+c)) vd
        (action B (32+c)) (gbond (action B (32+c))) book out ∧
      (∀ s i t, 0 < t → t ≤ 10 → (book s i).bid.IsPriceAt t (bid B c t)) ∧
      ∀ s i x, x ∈ Set.Icc (0:ℝ) 10 →
        let o := out s i () (shockVec B x)
        o.debt = idx B x ∧ |cash (book s i) o - Third.cash cut x| ≤ 8*h := by
  obtain ⟨_,⟨book,out,mark,_,real,_,qa,_⟩,_,_,_,err⟩ := p
  refine ⟨book,out,mark,qa,fun s i x hx => ?_⟩
  have hf : Feasible (stage B hB (32+c) s i) (book s i) (out s i () (shockVec B x)) :=
    (mark.auction s i).clears () (shockVec B x)
  exact ⟨real s i x hx, cash_approx hB h0 hT (fun t ht => qa s i t ht.1 ht.2)
    (fun t ht => (err t ht).1) (floor_approx hB h0 hT mesh hs) hf hx (real s i x hx)⟩

end
end OR03.Full.Extra.Transfers
