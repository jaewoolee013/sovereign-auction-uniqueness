import OR03Roots
import OR03GridFull
import OR03Raw

/-! Explicit regular grids, nonvacuity, and the cardinality consequence of small mesh. -/
open Filter Topology Set OR01 OR02
namespace OR03.Full
noncomputable section
variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {h : ℝ}

def uniform (n : ℕ) (i : Fin (n+2)) : ℝ := 10 * (i.val : ℝ) / ((n+1:ℕ):ℝ)

lemma uniform_menu (n : ℕ) :
    StrictMono (uniform n) ∧ uniform n 0 = 0 ∧ uniform n (Fin.last (n+1)) = 10 ∧
      Limit.MeshLE (Set.range (uniform n)) (10/((n+1:ℕ):ℝ)) := by
  have h : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have e : range (uniform n) = Limit.regular n := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
  refine ⟨?_,by simp [uniform],?_,by rw [e]; exact (Limit.regular_grid n).2.2⟩
  · intro a b hab
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Nat.cast_lt.mpr (show a.val < b.val from hab)) (by norm_num)) h
  · exact mul_div_cancel_right₀ _ h.ne'

include hB h0 hT in
lemma cardinal (mesh : Limit.MeshLE (range B) h) : 10 ≤ ((n+1:ℕ):ℝ)*h := by
  have hu (j : Fin (n+2)) : B j ≤ (j.val:ℝ)*h := by
    induction j using Fin.induction with
    | zero => simp [h0]
    | succ i hi =>
      have step := mesh _ ⟨_,rfl⟩ _ ⟨_,rfl⟩
        (hB (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (by
          rintro _ ⟨j,rfl⟩
          rcases le_or_gt j i.castSucc with hj|hj
          · exact Or.inl (hB.monotone hj)
          · exact Or.inr (hB.monotone (show i.succ ≤ j from hj)))
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc] at hi ⊢
      linarith
  simpa only [hT,Fin.val_last] using hu (Fin.last (n+1))

include hB h0 hT in
lemma regular_raw : Raw.Regular (FiniteDebt.economy B hB) cost id 7 := by
  refine ⟨rfl,FiniteDebt.bounds_zero hB h0,by norm_num [FiniteDebt.economy,grid],
    by norm_num [FiniteDebt.economy,grid],by norm_num [FiniteDebt.economy,grid],?_⟩
  intro s x b j r hr _
  have hu := FiniteDebt.bounds_ten hB hT b
  fin_cases s <;> norm_num [FiniteDebt.economy,grid,cost] <;> linarith

/-- Same non-shock primitives as Full. On sufficiently fine meshes, independent
    uncentered shocks give a single distribution of equilibrium outcomes. -/
theorem raw_on_menus {κ : ℝ} (hκ : 0 < κ) :
    ∃ η > 0, ∀ (m : ℕ) (G : Fin (m+2) → ℝ) (_ : StrictMono G), G 0 = 0 →
      G (Fin.last (m+1)) = 10 → Limit.MeshLE (range G) η →
      7 < Raw.gmean κ + Real.log ((m+2:ℕ):ℝ)/κ := by
  obtain ⟨N,hN⟩ := Raw.cardinal_threshold hκ 7
  let d : ℝ := ((N+1:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨10/d,by positivity,?_⟩
  intro m G hg ha hb hm
  have hc := cardinal hg ha hb hm
  rw [← mul_div_assoc,le_div_iff₀ hd] at hc
  apply hN
  have hv : ((N+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ) := by change d ≤ _; linarith
  have hh : N+1 ≤ m+1 := by exact_mod_cast hv
  omega

include hB h0 hT in
theorem full_grid (mesh : Limit.MeshLE (range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20) :
    ∃ H L, Implemented B hB H ∧ Implemented B hB L ∧
        42 < H ∧ 79/2 ≤ L ∧ L ≤ 81/2 ∧
        |H - 4417/100| ≤ 23/5*h ∧ |L - 40| ≤ 7*h ∧
        txn B (w B) H 10 = 4/5 ∧ txn B (w B) L 10 = 2/5 := by
  obtain ⟨H,L,rH,rL,hH,hL,hL',dh,dl⟩ := roots hB h0 hT mesh hs
  refine ⟨H,L,markov_full hB h0 hT (by linarith) rH,markov_full hB h0 hT hL rL,
    hH,hL,hL',dh,dl,?_,?_⟩
  · rw [txn_top hB hT (w_pos hB h0 hT),ite_eq_right (by linarith)]
  · rw [txn_top hB hT (w_pos hB h0 hT),ite_eq_left (by linarith)]

end
end OR03.Full
