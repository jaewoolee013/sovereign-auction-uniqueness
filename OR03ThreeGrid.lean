import OR03ExtraPrice
import OR03ExtraGrid
import OR03Aligned

/-! Joint certificates. The leftmost portion commands positive bids in all
three branches, even where there is a zero price on the last portion. -/
open Set MeasureTheory Filter Topology
namespace OR03.Full.Extra
open ContinuousDebt
noncomputable section
variable {n : ℕ} {B : Fin (n+2) → ℝ} {h t a : ℝ}

lemma front (ha : a ∈ Icc (4:ℝ) (43/10)) (ht : t ∈ Ioc (0:ℝ) 1) :
    1/5 ≤ rate a t := by
  unfold rate
  rw [min_eq_left (show t ≤ a by linarith [ht.2,ha.1]),
      min_eq_left (show t ≤ a+4 by linarith [ht.2,ha.1])]
  have h : 0 < 20 - t := by linarith [ht.2]
  field_simp
  linarith [ht.2,ha.1]

def Three (B : Fin (n+2) → ℝ) (hB : StrictMono B) (a h H L c : ℝ) : Prop :=
  StablePair B hB h H L ∧ Executed B hB c ∧ |c-a| ≤ 6*h ∧
  |next B (32+c) - (18-a)/20| ≤ 2/5*h ∧ 13/20 < next B (32+c) ∧
  (∀ t ∈ Ioc (0:ℝ) 10, |bid B c t - rate a t| ≤ 18/25*h ∧
    9/50 ≤ txn B (w B) L t - bid B c t ∧
    (t ≤ 1 → 4/25 ≤ bid B c t))

theorem three_grid (ha : a ∈ Icc (4:ℝ) (43/10)) (hr : residual a = 0)
    (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10)
    (mesh : Limit.MeshLE (range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20) :
    ∃ H L c, Three B hB a h H L c := by
  obtain ⟨H,L,p⟩ := any_mesh hB h0 hT mesh hs
  have hy := floor_approx hB h0 hT mesh hs
  obtain ⟨c,hc,eq⟩ := finite_root hy
  have he := distance hc hy eq ha hr
  have hn := risk_error hy ha he
  refine ⟨H,L,c,p,markov_extra hB h0 hT hc eq,he,hn,?_,?_⟩
  · linarith [(abs_le.mp hn).1,ha.2,hs.2]
  intro t ht
  obtain ⟨_,_,hH,_,_,_,hL,_⟩ := p
  have hq := (abs_le.mp (price_low hB h0 hT hy hL ht)).1
  have e := bid_error hB h0 hT hy ha he ht
  refine ⟨e,?_,?_⟩
  · linarith [(abs_le.mp e).2,hs.2,rate_gap ha ht]
  intro hl
  linarith [(abs_le.mp e).1,hs.2,front ha ⟨ht.1,hl⟩]

theorem four_aligned (E : Aligned.EqualSteps B h) (he : 8 ∈ range B) (hd : 8-h ∈ range B)
    (mesh : Limit.MeshLE (range B) h) :
    (∃ H, Implemented B E.inc H ∧ next B H = 0) ∧
    (∃ L, Implemented B E.inc L ∧ next B L = 3/10) ∧
    (∃ L, Implemented B E.inc L ∧ next B L = 3/10+h/40) ∧
    (∃ c, Executed B E.inc c ∧ 13/20 < next B (32+c)) ∧
    3/10 < 3/10+h/40 ∧ 3/10+h/40 < 13/20 := by
  obtain ⟨z,u,v,m,w,_⟩ := Aligned.three_aligned E he hd
  obtain ⟨a,ha,r⟩ := continuum_root
  obtain ⟨_,_,c,_,g,_,_,k,_⟩ := three_grid ha r E.inc E.bot E.top mesh ⟨E.pos.le,E.small⟩
  exact ⟨z,⟨_,u,m⟩,⟨_,v,w⟩,⟨c,g,k⟩,by linarith [E.pos],by linarith [E.small]⟩

end
end OR03.Full.Extra
