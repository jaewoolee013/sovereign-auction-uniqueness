import OR03LimitSync

/-! Exact solutions on the uniform subfamily containing eight. They also show
why decision convergence at the tie needs a one-sided choice of inherited debt. -/
open MeasureTheory Set Finset Filter Topology
namespace OR03.Full.Aligned
open ContinuousDebt
noncomputable section
variable {n : ℕ} {B : Fin (n+2) → ℝ} {h t c : ℝ}

structure EqualSteps (B : Fin (n+2) → ℝ) (h : ℝ) : Prop where
  inc : StrictMono B
  bot : B 0 = 0
  top : B (Fin.last (n+1)) = 10
  step : ∀ i : Fin (n+1), B i.succ = B i.castSucc + h
  pos : 0 < h
  small : h ≤ 1/20

def primitive (t h a d y : ℝ) :=
  if t ≤ y then (y-t)*(a*(y+t-h)+2*d)/40 else 0

lemma telescope (f : Fin (n+2) → ℝ) :
    ∑ i : Fin (n+1), (f i.succ - f i.castSucc) = f (Fin.last (n+1)) - f 0 := by
  have e := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [sum_sub_distrib]
  linarith

lemma affine (E : EqualSteps B h) (ht : t ∈ range B) (hc : t - h ≤ c ∧ c < t)
    (a d : ℝ) :
    expect (fun x => if c < z B x then a * z B x + d else 0) =
      (10-t)*(a*(10+t-h)+2*d)/40 + (a*10+d)/2 := by
  obtain ⟨j,rfl⟩ := ht
  have h0 := FiniteDebt.bounds_zero E.inc E.bot j
  have hT := FiniteDebt.bounds_ten E.inc E.top j
  rw [expect_floor B (fun x => if c < x then a*x+d else 0), Fin.sum_univ_castSucc,
      w_top E.inc E.bot E.top, E.top, ite_eq_left (hc.2.trans_le hT)]
  let f := fun i => primitive (B j) h a d (B i)
  have hf : f 0 = 0 := by
    simp only [f,primitive,E.bot]
    split_ifs with ho
    · rw [le_antisymm ho h0]; ring
    · rfl
  have hu : f (Fin.last (n+1)) = (10-B j)*(a*(10+B j-h)+2*d)/40 := by
    simp only [f,primitive,E.top,ite_eq_left hT]
  have eq (i : Fin (n+1)) :
      w B i.castSucc * (if c < B i.castSucc then a * B i.castSucc + d else 0) =
        f i.succ - f i.castSucc := by
    rw [w_cell E.inc E.bot E.top]
    simp only [f, primitive]
    by_cases hi : j ≤ i.castSucc
    · have h1 := E.inc.monotone hi
      have h2 := E.inc.monotone (hi.trans (Fin.castSucc_lt_succ (i:=i)).le)
      rw [ite_eq_left (hc.2.trans_le h1),ite_eq_left h1,ite_eq_left h2,E.step i]
      ring
    · have hu' : i.succ ≤ j := (lt_of_not_ge hi : i.castSucc < j)
      have he := E.inc.monotone hu'
      have lt := E.inc (show i.castSucc < j from lt_of_not_ge hi)
      rw [ite_eq_right (show ¬ c < B i.castSucc by linarith [E.step i,hc.1]),ite_eq_right lt.not_ge]
      split_ifs with hq
      · rw [le_antisymm hq he]; ring
      · ring
  rw [sum_congr rfl (fun i _ => eq i),telescope,hu,hf]
  ring

lemma mean (E : EqualSteps B h) : expect (z B) = 15/2 - h/4 := by
  have e := affine E (show (0:ℝ) ∈ range B from ⟨_, E.bot⟩)
    (c:=-h) ⟨by linarith, by linarith [E.pos]⟩ 1 0
  have ep (x : ℝ) : -h < z B x := by
    unfold z
    linarith [E.pos,FiniteDebt.bounds_zero E.inc E.bot (idx B x)]
  simp only [ep,↓reduceIte,one_mul,add_zero] at e
  linarith

lemma formulas (E : EqualSteps B h) (ht : t ∈ range B) (hc : t - h ≤ c ∧ c < t) :
    response (z B) c =
       1217/100 - 23*h/20 - 4/5*((10-t)*(10+t-h)/40 + 5)
       + 1/2*((10-t)*(10+t-h-2*c)/40 + (10-c)/2) ∧
    risky B c = (10-t)/20 + 1/2 := by
  have l := affine E ht hc 1 0
  have r := affine E ht hc 0 1
  have p := affine E ht hc 1 (-c)
  simp only [one_mul,add_zero,zero_mul,zero_add] at l r p
  have ex (x : ℝ) : max (z B x - c) 0 = if c < z B x then z B x + -c else 0 := by
    split_ifs
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]
  unfold response loss excess highValue risky
  simp only [ex,l,r,p,mean E]
  constructor <;> ring

def c₁ (h : ℝ) := 8 - 227*h/260
def c₂ (h : ℝ) := 8 - h*(291/200-3*h/200)/(13/10+h/40)

lemma cuts (hp : 0 < h) (hs : h ≤ 1/20) :
    (8 - h ≤ c₁ h ∧ c₁ h < 8) ∧ (8-h-h ≤ c₂ h ∧ c₂ h < 8-h) := by
  have ha : 0 < 13/10+h/40 := by linarith
  unfold c₁ c₂
  refine ⟨⟨by linarith, by linarith⟩,?_,?_⟩
  · rw [le_sub_comm,div_le_iff₀ ha]
    nlinarith
  · rw [sub_lt_comm,lt_div_iff₀ ha]
    nlinarith [mul_nonneg hp.le (show 0 ≤ 1/20 - h by linarith)]

lemma branch (E : EqualSteps B h) (hc : 15/2 ≤ c) (hc' : c < 8) (he : 8 ∈ range B)
    (hr : response (z B) c = c) :
    Implemented B E.inc (c+32) ∧ next B (c+32) = risky B c / 2 ∧
    action B (c+32) 1 (idx B 8) = false := by
  have hr' : Root B (w B) (c+32) := by rwa [root_iff,add_sub_cancel_right]
  have hi : 79/2 ≤ c+32 := by linarith
  refine ⟨markov_full E.inc E.bot E.top hi hr',?_,?_⟩
  · rw [next_eq E.inc E.top hi,add_sub_cancel_right]
  · obtain ⟨j,hj⟩ := he
    have hz := E.inc.monotone (le_idx B hj.le)
    change decide ((32:ℝ) ≤ c+32 - B (idx B 8)) = false
    exact decide_eq_false (by linarith)

theorem three_aligned (E : EqualSteps B h) (he : 8 ∈ range B) (hd : 8-h ∈ range B) :
    (∃ H, Implemented B E.inc H ∧ next B H = 0) ∧
    Implemented B E.inc (c₁ h+32) ∧ Implemented B E.inc (c₂ h+32) ∧
    next B (c₁ h+32) = 3/10 ∧ next B (c₂ h+32) = 3/10+h/40 ∧
    action B (c₁ h+32) 1 (idx B 8) = false ∧
    action B (c₂ h+32) 1 (idx B 8) = false ∧ d false 1 8 = true := by
  obtain ⟨a,b⟩ := cuts E.pos E.small
  obtain ⟨u,v⟩ := formulas E he a
  obtain ⟨r,s⟩ := formulas E hd b
  have h1 : response (z B) (c₁ h) = c₁ h := by rw [u]; unfold c₁; ring
  have h2 : response (z B) (c₂ h) = c₂ h := by
    have hp : 0 < 13/10+h/40 := by linarith [E.pos]
    rw [r]
    unfold c₂
    have ep := div_mul_cancel₀ (h*(291/200-3*h/200)) hp.ne'
    generalize h*(291/200-3*h/200)/(13/10+h/40) = u' at ep ⊢
    linarith only [ep]
  obtain ⟨i,j,k⟩ := branch E (by linarith [a.1,E.small]) a.2 he h1
  obtain ⟨l,m,o⟩ := branch E (by linarith [b.1,E.small]) (by linarith [b.2,E.pos]) he h2
  have hl : 42 < highValue (z B) := by unfold highValue; rw [mean E]; linarith [E.small]
  refine ⟨⟨_,markov_full E.inc E.bot E.top (by linarith) (high_root E.inc E.top hl.le),?_⟩,
    i,l,by rw [j,v]; norm_num,by rw [m,s]; ring,k,o,by norm_num [d,R,K,vd]⟩
  rw [next_eq E.inc E.top (by linarith)]
  have heq : ∀ x, z B x ≤ highValue (z B)-32 :=
    fun _ => (FiniteDebt.bounds_ten E.inc E.top _).trans (by linarith)
  simp only [risky,fun x => not_lt.mpr (heq x), ↓reduceIte,expect_const,zero_div]

theorem aligned_family (k : ℕ) (hk : 39 ≤ k) :
    let G := uniform (5*k+4)
    let Δ := 10/((5*k+4+1:ℕ):ℝ)
    EqualSteps G Δ ∧ (8:ℝ) ∈ range G ∧ 8-Δ ∈ range G := by
  intro G Δ
  have ep : 0 < ((5*k+4+1:ℕ):ℝ) := by positivity
  have hp (j : Fin (5*k+4+1)) : G j.succ = G j.castSucc + Δ := by
    simp only [G,uniform,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,Δ]
    ring
  obtain ⟨a,b,c,_⟩ := uniform_menu (5*k+4)
  have hu : Δ ≤ 1/20 := by
    unfold Δ
    rw [div_le_iff₀ ep]
    push_cast
    linarith [show (39:ℝ) ≤ k by exact_mod_cast hk]
  let j : Fin (5*k+4+1) := ⟨4*k+3,by omega⟩
  have he : G j.succ = 8 := by
    unfold G uniform
    rw [div_eq_iff ep.ne']
    simp only [j,Fin.val_succ]
    push_cast
    ring
  exact ⟨⟨a,b,c,hp,by unfold Δ; positivity,hu⟩,⟨_,he⟩,⟨j.castSucc,by linarith [hp j]⟩⟩

end
end OR03.Full.Aligned
