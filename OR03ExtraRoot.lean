import OR03ExtraDefs

/-! A second pair of cutoffs, where both public states sometimes default. -/
open MeasureTheory Set
namespace OR03.Full.Extra
noncomputable section
variable {h c d : ℝ} {y : ℝ → ℝ}
abbrev W := Icc (7/2:ℝ) 5
def shift (y : ℝ → ℝ) (c : ℝ) := (rhs y c+c)/2

lemma cut_mono (hy : Approx y h) (h0 : 0 ≤ c) (hcd : c ≤ d) :
    loss y d ≤ loss y c ∧ excess y c ≤ excess y d + (d-c) := by
  have hl : loss y d ≤ loss y c := by
    apply expect_mono (iLoss hy.mono (h0.trans hcd)) (iLoss hy.mono h0)
    intro x _
    split_ifs <;> linarith
  have he : excess y c ≤ excess y d + (d-c) := by
    unfold excess
    conv_rhs => rhs; rw [← expect_const (d-c)]
    rw [← expect_add (iExcess hy.mono d) intervalIntegrable_const]
    apply expect_mono (iExcess hy.mono c) ((iExcess hy.mono d).add intervalIntegrable_const)
    intro x _
    exact max_le (by linarith [le_max_left (y x-d) 0]) (by linarith [le_max_right (y x-d) 0])
  exact ⟨hl,he⟩

lemma shift_mono (hy : Approx y h) : MonotoneOn (shift y) W := by
  intro p hp q _ h
  obtain ⟨a,b⟩ := cut_mono hy (show 0 ≤ p by linarith [hp.1]) h
  obtain ⟨e,f⟩ := cut_mono hy (show 0 ≤ p+4 by linarith [hp.1]) (add_le_add_left h 4)
  unfold shift rhs
  linarith

lemma loss_ext (hy : Approx y h) (hc : c ∈ Icc (7/2:ℝ) 9) :
    5+(100-c^2)/40 - 3/2*h ≤ loss y c ∧ loss y c ≤ 5+(100-c^2)/40 := by
  have h0 : 0 ≤ c := by linarith [hc.1]
  have h1 : c < 10 := by linarith [hc.2]
  have h2 : c+h < 10 := by linarith [hc.2,hy.size.2]
  have h3 := add_nonneg h0 hy.size.1
  have idm : Monotone (fun x : ℝ => x) := monotone_id
  constructor
  · have e : expect (fun x => if c+h < x then x else 0) - h ≤ loss y c := by
      conv_lhs => rhs; rw [← expect_const h]
      rw [← expect_sub (iLoss idm h3) intervalIntegrable_const]
      apply expect_mono ((iLoss idm h3).sub intervalIntegrable_const) (iLoss hy.mono h0)
      intro x hx
      obtain ⟨a,b,d⟩ := hy.floor x hx
      split_ifs <;> linarith [hy.size.1]
    rw [expect_gt h3 h2] at e
    nlinarith [mul_nonneg hy.size.1 (show 0 ≤ 20 - 2*c - h by linarith [hy.size.2,hc.2])]
  · rw [← expect_gt h0 h1]
    apply expect_mono (iLoss hy.mono h0) (iLoss idm h0)
    intro x hx
    have := (hy.floor x hx).2.1
    split_ifs <;> linarith

lemma excess_ext (hy : Approx y h) (hc : c ∈ Icc (7/2:ℝ) 9) :
    (10-c)/2+(10-c)^2/40 - h ≤ excess y c ∧ excess y c ≤ (10-c)/2+(10-c)^2/40 := by
  have h0 : 0 ≤ c := by linarith [hc.1]
  have h1 : c < 10 := by linarith [hc.2]
  have idm : Monotone (fun x : ℝ => x) := monotone_id
  rw [← expect_pos h0 h1]
  constructor
  · conv_lhs => rhs; rw [← expect_const h]
    rw [← expect_sub (iExcess idm c) intervalIntegrable_const]
    apply expect_mono ((iExcess idm c).sub intervalIntegrable_const) (iExcess hy.mono c)
    intro x hx
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · linarith [(hy.floor x hx).2.2, le_max_left (y x-c) 0]
    · linarith [hy.size.1,le_max_right (y x-c) 0]
  · exact expect_mono (iExcess hy.mono c) (iExcess idm c) fun x hx =>
      max_le_max (sub_le_sub_right (hy.floor x hx).2.1 c) le_rfl

lemma estimates (hy : Approx y h) (hc : c ∈ W) :
    |rhs y c - c - residual c| ≤ 28/5*h := by
  have e : c ∈ Icc (7/2:ℝ) 9 := ⟨hc.1,by linarith [hc.2]⟩
  have f : c+4 ∈ Icc (7/2:ℝ) 9 := ⟨by linarith [hc.1],by linarith [hc.2]⟩
  obtain ⟨a,b⟩ := high_near hy
  obtain ⟨g,i⟩ := loss_ext hy e
  obtain ⟨j,k⟩ := loss_ext hy f
  obtain ⟨l,m⟩ := excess_ext hy e
  obtain ⟨p,q⟩ := excess_ext hy f
  unfold rhs residual
  rw [abs_le]
  constructor <;> linarith [hy.size.1]

theorem finite_root (hy : Approx y h) : ∃ c ∈ W, rhs y c = c := by
  have hl : (7/2:ℝ) ∈ W := by norm_num [W]
  have hr : (5:ℝ) ∈ W := by norm_num [W]
  have a := (abs_le.mp (estimates hy hl)).1
  have b := (abs_le.mp (estimates hy hr)).2
  norm_num [residual] at a b
  have self : MapsTo (shift y) W W := by
    intro x hx
    have u := shift_mono hy hl hx hx.1
    have v := shift_mono hy hx hr hx.2
    unfold shift at u v ⊢
    constructor <;> linarith [hy.size.2]
  let f : W →o W := ⟨fun x => ⟨_,self x.property⟩,
    fun a' b' h' => shift_mono hy a'.property b'.property h'⟩
  let : Fact ((7/2:ℝ) ≤ 5) := ⟨by norm_num⟩
  let x := OrderHom.lfp f
  have eq : shift y x.val = x.val := congrArg Subtype.val (OrderHom.map_lfp f)
  exact ⟨x.val,x.property,by unfold shift at eq; linarith⟩

theorem continuum_root : ∃ t ∈ Icc (4:ℝ) (43/10), residual t = 0 := by
  have r : (0:ℝ) ∈ Icc (residual (43/10)) (residual 4) := by norm_num [residual]
  have q : Continuous residual := by unfold residual; fun_prop
  exact intermediate_value_Icc' (by norm_num : (4:ℝ) ≤ 43/10) q.continuousOn r

lemma distance (hc : c ∈ W) (hy : Approx y h) (he : rhs y c = c)
    {t : ℝ} (ht : t ∈ Icc (4:ℝ) (43/10)) (hr : residual t = 0) :
    |c-t| ≤ 6*h := by
  have e := abs_le.mp (estimates hy hc)
  rw [he] at e
  have k : 0 ≤ 174/100-13/200*(c+t)-1 := by linarith [hc.2,ht.2]
  unfold residual at hr e
  rw [abs_le]
  rcases le_total c t with u|u
  · have := mul_nonneg (sub_nonneg.mpr u) k
    constructor <;> nlinarith [e.1,e.2,hy.size.1]
  · have := mul_nonneg (sub_nonneg.mpr u) k
    constructor <;> nlinarith [e.1,e.2,hy.size.1]

end
end OR03.Full.Extra
