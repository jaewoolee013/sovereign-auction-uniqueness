import OR03LimitExpect
import Mathlib.Order.FixedPoints

/-! A finite floor rule need not have a continuous fixed point residual.
Adding half the cutoff to the two sides yields an order preserving self-map. -/
open MeasureTheory Set
namespace OR03.Full
noncomputable section
abbrev Window := Icc (15/2 : ℝ) (17/2)
def highValue (y : ℝ → ℝ) := 40 - 33/100 + 3/5 * expect y - 4 * (15/2 - expect y)
def loss (y : ℝ → ℝ) (c : ℝ) := expect (fun x => if c < y x then y x else 0)
def excess (y : ℝ → ℝ) (c : ℝ) := expect (fun x => max (y x-c) 0)
def response (y : ℝ → ℝ) (c : ℝ) := highValue y - 32 - 4/5 * loss y c + 1/2 * excess y c
def adjusted (y : ℝ → ℝ) (c : ℝ) := (response y c + c/2) * (2/3)

structure Approx (y : ℝ → ℝ) (h : ℝ) : Prop where
  mono : Monotone y
  floor : ∀ x ∈ Icc (0:ℝ) 10, 0 ≤ y x ∧ y x ≤ x ∧ x - y x ≤ h
  size : 0 ≤ h ∧ h ≤ 1/20

variable {y : ℝ → ℝ} {h c d : ℝ}
lemma ii {f : ℝ → ℝ} (hf : Monotone f) : IntervalIntegrable f volume 0 10 :=
  hf.intervalIntegrable

lemma iLoss (hy : Monotone y) (hc : 0 ≤ c) :
    IntervalIntegrable (fun x => if c < y x then y x else 0) volume 0 10 := by
  apply ii
  intro x z hx
  have hz := hy hx
  dsimp
  split_ifs <;> linarith

lemma iExcess (hy : Monotone y) (c : ℝ) :
    IntervalIntegrable (fun x => max (y x-c) 0) volume 0 10 :=
  ii (fun _ _ hxy => max_le_max (sub_le_sub_right (hy hxy) _) le_rfl)

lemma adjust_mono (hy : Approx y h) : MonotoneOn (adjusted y) Window := by
  intro c hc d hd hcd
  have h0 : 0 ≤ c := by linarith [hc.1]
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
  unfold adjusted response
  linarith

lemma expect_floor_bounds (hy : Approx y h) : 15/2 - h ≤ expect y ∧ expect y ≤ 15/2 := by
  have hi := ii (f := fun x => x) monotone_id
  rw [← expect_id]
  constructor
  · conv_lhs => rhs; rw [← expect_const h]
    rw [← expect_sub hi intervalIntegrable_const]
    exact expect_mono (hi.sub intervalIntegrable_const) (ii hy.mono)
      (fun x hx => by linarith [(hy.floor x hx).2.2])
  · exact expect_mono (ii hy.mono) hi fun x hx => (hy.floor x hx).2.1

lemma high_near (hy : Approx y h) :
    4417/100 - 23/5*h ≤ highValue y ∧ highValue y ≤ 4417/100 := by
  obtain ⟨a,b⟩ := expect_floor_bounds hy
  unfold highValue
  constructor <;> linarith

lemma loss_bounds (hy : Approx y h) (hc : c ∈ Window) :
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

lemma excess_bounds (hy : Approx y h) (hc : c ∈ Window) :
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

lemma uniform_error (hy : Approx y h) (hc : c ∈ Window) :
    |response y c - F c| ≤ 51/10*h := by
  obtain ⟨a,b⟩ := high_near hy
  obtain ⟨d,e⟩ := loss_bounds hy hc
  obtain ⟨f,g⟩ := excess_bounds hy hc
  unfold response F
  rw [abs_le]
  constructor <;> linarith [hy.size.1]

/-- The jumps at finite grid points are allowed. No continuity or interpolation of
    a default probability is used. -/
theorem low_root (hy : Approx y h) :
    ∃ c ∈ Window, response y c = c ∧ |c-8| ≤ 7*h := by
  have hl : (15/2:ℝ) ∈ Window := by norm_num [Window]
  have hr : (17/2:ℝ) ∈ Window := by norm_num [Window]
  have a := (abs_le.mp (uniform_error hy hl)).1
  have b := (abs_le.mp (uniform_error hy hr)).2
  norm_num [F] at a b
  have self : MapsTo (adjusted y) Window Window := by
    intro x hx
    have u := adjust_mono hy hl hx hx.1
    have v := adjust_mono hy hx hr hx.2
    unfold adjusted at u v ⊢
    constructor <;> linarith [hy.size.2]
  let f : Window →o Window := ⟨fun x => ⟨_,self x.property⟩,
    fun a' b' h' => adjust_mono hy a'.property b'.property h'⟩
  let : Fact ((15/2:ℝ) ≤ 17/2) := ⟨by norm_num⟩
  let x := OrderHom.lfp f
  have eq : adjusted y x.val = x.val := congrArg Subtype.val (OrderHom.map_lfp f)
  have er : response y x.val = x.val := by unfold adjusted at eq; linarith
  refine ⟨x.val,x.property,er,?_⟩
  have he := abs_le.mp (uniform_error hy x.property)
  rw [er] at he
  have hx := F_residual x.val
  have hc : x.val ≤ 17/2 := x.property.2
  have hf : 0 ≤ (496 - 13*x.val) - 360 := by linarith
  rw [abs_le]
  rcases le_total x.val 8 with hi | hi
  · have := mul_nonneg (sub_nonneg.mpr hi) hf
    constructor <;> nlinarith [he.1,hy.size.1]
  · have := mul_nonneg (sub_nonneg.mpr hi) hf
    constructor <;> nlinarith [he.2,hy.size.1]
end
end OR03.Full
