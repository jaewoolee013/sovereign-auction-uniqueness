import OR03GridCollapse

/-! Beyond the cardinality threshold the usual uncentered iid shock prescription
has an equilibrium and a unique outcome. The lot labels and tie allocations are free. -/
open MeasureTheory Finset OR01 OR02
namespace OR03.Raw
noncomputable section
variable {n : ℕ} {S X L : Type*} [Fintype S] [Fintype X] [Fintype L]
  {R : Repeated (Fin (n+1)) X S} {h : S → ℝ} {u : ℝ → ℝ} {κ K : ℝ}

abbrev Pair (n : ℕ) (S : Type*) := (S → Fin (n+1) → ℝ) × (S → ℝ)
def future (v : Pair n S) (s : S) (b : Fin (n+1)) := max (v.1 s b) (v.2 s)
def up (R : Repeated (Fin (n+1)) X S) (h : S → ℝ) (u : ℝ → ℝ) (κ : ℝ) (v : Pair n S) :
    Pair n S :=
  (fun s b => ∑ x, R.μ s x * emaxN (iid κ n)
    ((R.stage (future v) (fun _ _ => 1) s b).val u (fun _ => R.δ) x),
   fun s => ∑ x, R.μ s x * u (R.y s - R.g s x) - h s + R.β * ∑ t, R.pr s t * v.2 t)

lemma up_contraction (H : Regular R h u K) (κ : ℝ) :
    ContractingWith ⟨R.β,H.β0⟩ (up R h u κ) := by
  refine ⟨by exact_mod_cast (show (⟨R.β,H.β0⟩ : NNReal).val < 1 from H.β1),
    LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  have h1 : ∀ s, |v.2 s - w.2 s| ≤ dist v w := by
    intro s
    rw [← Real.dist_eq,Prod.dist_eq]
    exact (dist_le_pi_dist v.2 w.2 s).trans (le_max_right _ _)
  have h2 : ∀ s j, |future v s j - future w s j| ≤ dist v w := by
    intro s j
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (h1 s))
    rw [← Real.dist_eq,Prod.dist_eq]
    exact (dist_le_pi_dist (v.1 s) (w.1 s) j).trans
      ((dist_le_pi_dist v.1 w.1 s).trans (le_max_left _ _))
  have nn := mul_nonneg H.β0 (dist_nonneg (x:=v) (y:=w))
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff nn).2 fun s => (dist_pi_le_iff nn).2 fun b => ?_)
    ((dist_pi_le_iff nn).2 fun s => ?_)
  · rw [Real.dist_eq]
    unfold up
    dsimp only
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    refine mean_abs (fun x => (R.μ_pos s x).le) (R.μ_sum s) fun x =>
      emaxN_close (fun j => integrable_coordinate (integrable_gumbel κ) j) fun j => ?_
    let E := R.stage (future v) (fun _ _ => 1) s b
    let c := u (E.cons (fun _ => R.δ) x j)
    change |c + R.β * (∑ t, R.pr s t * future v t j) -
      (c + R.β * (∑ t, R.pr s t * future w t j))| ≤ _
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg H.β0]
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_left (mean_abs (R.pr_nonneg s) (R.pr_sum s) (fun t => h2 t j)) H.β0
  · rw [Real.dist_eq]
    unfold up
    dsimp only
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg H.β0]
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_left (mean_abs (R.pr_nonneg s) (R.pr_sum s) h1) H.β0

lemma fair_one (R : Repeated (Fin (n+1)) X S) (V : S → Fin (n+1) → ℝ) (s : S)
    (b j : Fin (n+1)) : (R.stage V (fun _ _ => 1) s b).EQ j = 1 := by
  change ∑ t, R.pr s t * 1 = 1
  simp only [mul_one,R.pr_sum]

def distPolicy (R : Repeated (Fin (n+1)) X S) (u : ℝ → ℝ) (κ : ℝ)
    (V : S → Fin (n+1) → ℝ) (s : S) (b : Fin (n+1)) (x : X) :=
  choiceLaw (iid κ n) ((R.stage V (fun _ _ => 1) s b).val u (fun _ => R.δ) x)

lemma fair_grid (R : Repeated (Fin (n+1)) X S) (V : S → Fin (n+1) → ℝ) (u : ℝ → ℝ)
    (κ : ℝ) (s : S) (b : Fin (n+1)) :
    IsEquilibrium (R.stage V (fun _ _ => 1) s b) (choiceLaw (iid κ n)) u
      (fun _ => R.δ) (distPolicy R u κ V s b) := by
  refine ⟨fun _ _ => rfl,fun j => ?_⟩
  simp only [fair_one,mul_one]
  rfl

/-- The contraction uses the option to walk away. At the fixed point it is strictly dominated.
The price thus guessed is justified by lenders' actual future receipts. -/
theorem large_exists (H : Regular R h u K) (hκ : 0 < κ)
    (hN : K < gmean κ + Real.log ((n+1 : ℕ) : ℝ) / κ) :
    ∃ VR VD, ∃ (q : S → Fin (n+1) → Quotes (Fin (n+1))), ∃ o,
      R.Markov h (iid κ n) u VR VD (fun _ _ => true) (fun _ _ => 1) q o := by
  let C := up_contraction H κ
  let v := C.fixedPoint _
  have hv : up R h u κ v = v := C.fixedPoint_isFixedPt
  have hd : ∀ s, v.2 s = ∑ x, R.μ s x * u (R.y s - R.g s x) - h s +
      R.β * ∑ t, R.pr s t * v.2 t := fun s => congrFun (congrArg Prod.snd hv.symm) s
  have hr : ∀ s b, v.1 s b = (up R h u κ v).1 s b :=
    fun s b => congrFun (congrFun (congrArg Prod.fst hv.symm) s) b
  have hs : ∀ s b, v.2 s < v.1 s b := by
    intro s b
    rw [hr s b]
    exact strict_stage (Q := fun _ _ => 1) (V := future v) (b := b) (VD := v.2)
      H hκ hN (fun _ _ => le_max_right _ _) (fun _ => ⟨R.δ_pos.le,H.δ1⟩) (hd s)
  have he : Repeated.cont v.1 v.2 (fun _ _ => true) = future v := by
    funext s j
    exact (max_eq_left (hs s j).le).symm
  have g := fun s b => grid_to_source (gumbel_noTies hκ) (fair_grid R (future v) u κ s b)
    (fun _ _ _ _ _ _ => le_rfl)
  choose q o heq hq hp using g
  refine ⟨v.1,v.2,q,o,?_,?_,hd,?_,?_⟩
  · rw [he]; exact heq
  · intro s b
    rw [he]
    exact (hr s b).trans (sum_congr rfl fun x _ => by rw [source_value (heq s b) (hq s b) x])
  · exact fun s b => ⟨fun _ => (hs s b).le,fun h => by contradiction⟩
  · intro s b
    simp [H.one]

variable {VR : S → Fin (n+1) → ℝ} {VD : S → ℝ} {d : S → Fin (n+1) → Bool}
  {Q : S → Fin (n+1) → ℝ} {q : S → Fin (n+1) → Quotes L}
  {o : S → Fin (n+1) → X → (Fin (n+1) → ℝ) → Outcome (Fin (n+1)) L}

/-- All equilibrium outcomes, even with different book sizes, are identified by
    the same values, repayment rule, choice probabilities and prices. -/
theorem large_identified (H : Regular R h u K) (hκ : 0 < κ)
    (hN : K < gmean κ + Real.log ((n+1 : ℕ) : ℝ) / κ)
    (M : R.Markov h (iid κ n) u VR VD d Q q o) :
    (VR,VD) = (up_contraction H κ).fixedPoint _ ∧
    (∀ s b, d s b = true ∧ Q s b = 1 ∧ VD s < VR s b) ∧
    (∀ s b, law (iid κ n) (o s b) = distPolicy R u κ VR s b) ∧
    (∀ s b j t, 0 < t → t ≤ R.debt j → (q s b).bid.IsPriceAt t R.δ) := by
  have hs := strict_repayment H hκ hN M
  have hd : d = fun _ _ => true := funext fun s => funext fun b => (hs s b).2.1
  have hq : Q = fun _ _ => 1 := funext fun s => funext fun b => (hs s b).2.2
  have eq : Repeated.cont VR VD d = VR := by
    funext s b
    simp [Repeated.cont,hd]
  have fg : future (VR,VD) = VR := by
    funext s b
    exact max_eq_left (hs s b).1.le
  have mk (s b) : SourceEquilibrium (R.stage VR (fun _ _ => 1) s b) (iid κ n) u (q s b) (o s b) := by
    rw [← hq, ← eq]
    exact M.auction s b
  have atPrice (s b) : Quoted (R.stage VR (fun _ _ => 1) s b) (q s b) (fun _ => R.δ) ∧
      law (iid κ n) (o s b) = distPolicy R u κ VR s b := by
    obtain ⟨p,g,q',_⟩ := source_to_grid (gumbel_noTies hκ) (positive hκ) (mk s b)
    have ep := fixed_price hκ (fair_one R VR s b) g
    subst p
    exact ⟨q',funext fun x => funext fun j => g.policy x j⟩
  refine ⟨(up_contraction H κ).fixedPoint_unique ?_,
    fun s b => ⟨(hs s b).2.1,(hs s b).2.2,(hs s b).1⟩,
    fun s b => (atPrice s b).2,fun s b j _ ht hj => every_price H hκ hN M s b j ht hj⟩
  apply Prod.ext
  · funext s b
    have e := M.repay s b
    rw [eq,hq] at e
    unfold up
    dsimp only
    rw [fg]
    exact (e.trans (sum_congr rfl fun x _ => by rw [source_value (mk s b) (atPrice s b).1 x])).symm
  · exact funext fun s => (M.exclusion s).symm

end
end OR03.Raw
