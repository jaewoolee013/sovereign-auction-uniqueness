import OR03Compare
import OR03TimingStrict
import OR02SmoothSource

/-! Exact set of active pure pre-observation prices. Also proves that an
    interior post-observation transaction cannot be replicated by another
    pure pre-observation regime on the same primitives. -/
open MeasureTheory Finset OR01 OR02
namespace OR03.Timing
noncomputable section
variable {κ b t : ℝ} {V Q : Val} {u : ℝ → ℝ} {D : I → ℝ}
variable {L : Type} [Fintype L] {d : I → I → Bool} {q : I → I → Quotes L}
  {o : I → I → Unit → Shock → Outcome I L}

lemma never_borrow_lower (κ : ℝ) (v : I → ℝ) :
    v 0 - K (law κ) ≤ emaxN (law κ) v := by
  have he : v 0 - K (law κ) = ∫ ε, (v 0 - mass ε) ∂law κ := by
    rw [integral_sub (integrable_const _) (mass_int (gumbel_mom κ))]; simp [K]
  rw [he]
  refine integral_mono ((integrable_const _).sub (mass_int (gumbel_mom κ)))
    (emaxN_integrable (gumbel_mom κ) _) (fun ε => le_trans ?_ (best_ge v ε 0))
  change v 0 - (|ε 0| + |ε 1|) ≤ v 0 + ε 0
  linarith [neg_le_abs (ε 0),abs_nonneg (ε 1)]

variable (hκ : 0 < κ) (hb : 0 < b)
  (M : (coarse β δ (b+1) b delta_pos hb).Markov (cost b) (law κ) u V D d Q q o)

include hκ M in
lemma repay_lower (s i : I) :
    u (b+1 - ![0,b] i) + β*((Repeated.cont V D d 0 0 + Repeated.cont V D d 1 0)/2)
      - K (law κ) ≤ V s i := by
  obtain ⟨p,_,hq,_⟩ := source_to_grid (gumbel_noTies hκ) (support_all hκ) (M.auction s i)
  rw [M.repay s i, univ_unique, sum_singleton]
  change _ ≤ 1 * ∫ ε, payoff _ _ _ () ε _ ∂law κ
  rw [one_mul,source_value (M.auction s i) hq]
  refine le_trans (le_of_eq ?_) (never_borrow_lower κ _)
  rw [Economy.val,coarse_cons,coarse_EV]
  simp [coarse,Repeated.stage]

include hκ M in
theorem safe_always (hK : K (law κ) ≤ b/1000) (hu : LinearBand b u) :
    d 0 1 = true ∧ ∀ s, d s 0 = true := by
  have hd (s : I) : D s = u (b+1) - cost b s + β*((D 0 + D 1)/2) := by
    have e := M.exclusion s
    simpa [coarse,Fin.sum_univ_two,div_eq_mul_inv,add_mul,mul_comm,mul_add] using e
  have h1 := abs_le.mp (hu (b+1) ⟨by linarith,by linarith⟩)
  have h2 := abs_le.mp (hu 1 ⟨by linarith,by linarith⟩)
  have hD0 := hd 0
  have hD1 := hd 1
  norm_num [cost,β] at hD0 hD1
  have d0 : 0 ≤ D 0 ∧ D 0 ≤ b/200 := by constructor <;> linarith
  have d1 : 0 ≤ D 1 ∧ D 1 ≤ 61*b/100 := by constructor <;> linarith
  have w (s : I) : D s ≤ Repeated.cont V D d s 0 ∧ V s 0 ≤ Repeated.cont V D d s 0 := by
    have hm := M.decision s 0
    unfold Repeated.cont
    cases he : d s 0
    · exact ⟨le_rfl,hm.2 he⟩
    · exact ⟨hm.1 he,le_rfl⟩
  have positive (s : I) : 99*b/100 ≤ V s 0 := by
    have a := repay_lower hκ hb M s 0
    norm_num [β] at a
    linarith [d0.1,d1.1,(w 0).1,(w 1).1]
  have force (s i : I) (hr : D s < V s i) : d s i = true := by
    cases he : d s i
    · exact absurd ((M.decision s i).2 he) (not_le.mpr hr)
    · rfl
  constructor
  · apply force
    have a := repay_lower hκ hb M 0 1
    norm_num [β] at a
    linarith [d0.2,positive 0,positive 1,(w 0).2,(w 1).2]
  · intro s
    apply force
    fin_cases s
    · change D 0 < V 0 0; linarith [positive 0,d0.2]
    · change D 1 < V 1 0; linarith [positive 1,d1.2]

include hκ M in
theorem only_two (hK : K (law κ) ≤ b/1000) (hu : LinearBand b u)
    (s i : I) (x p : ℝ) (hx : 0 < x) (hxb : x ≤ b) (hp : (q s i).bid.IsPriceAt x p) :
    p = 2/5 ∨ p = 4/5 := by
  have e := hp.unique ((price_trade hκ hb (M.auction s i)).2 x hx hxb)
  have v (j : I) : Q j 1 = if d j 1 then 1 else 0 := by
    rw [M.lender]
    simp [coarse]
  rw [e,v 0,v 1,(safe_always hκ hb M hK hu).1,ite_eq_left rfl]
  split_ifs <;> norm_num [δ]

def PrePrice (κ b : ℝ) (hb : 0 < b) (u : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (V : Val) (D : I → ℝ) (d : I → I → Bool)
    (Q : Val) (q : I → I → Quotes L) (o : I → I → Unit → Shock → Outcome I L),
    (coarse β δ (b+1) b delta_pos hb).Markov (cost b) (law κ) u V D d Q q o ∧
    ∃ s, d s 0 = true ∧ 0 < (law κ).real {ε | (o s 0 () ε).debt = 1} ∧
      (q s 0).bid.IsPriceAt b p

lemma attained {low : Bool} (A : ActivePre (law κ) b hb u low t) :
    PrePrice κ b hb u t := by
  obtain ⟨r,D',q',o',M',_,hr⟩ := A
  exact ⟨I,inferInstance,_,_,_,_,_,_,M',0,(hr 0).1,(hr 0).2.1,(hr 0).2.2 b hb le_rfl⟩

theorem exact_comparison {κ : ℝ} (hk : 0 < κ) :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ η > 0, ∀ γ, 0 ≤ γ → γ < η →
      Compared (law κ) b hb (crra γ) ∧
      ∀ p, PrePrice κ b hb (crra γ) p ↔ p = 2/5 ∨ p = 4/5 := by
  let B := 1000 * K (law κ) + 1
  have nn : 0 ≤ K (law κ) := K_nn
  have hB : 0 < B := by unfold B; linarith
  have hK : K (law κ) ≤ B / 1000 := by unfold B; linarith
  obtain ⟨η,hη,H⟩ := timing_for_debt hk hB hK
  obtain ⟨τ,hτ,hc⟩ := crra_close (A := 1+2*B) (by linarith) (η := B/1000) (by positivity)
  refine ⟨B,hB,min η τ,lt_min hη hτ,fun γ g₀ g₁ => ?_⟩
  obtain ⟨e,f,h₁,h₂,h₃⟩ := H γ g₀ (lt_min_iff.mp g₁).1
  have a := active hk hB e
  have c := active hk hB f
  refine ⟨⟨a,c,liftBand hk hB h₁,liftBand hk hB h₂,liftBand hk hB h₃⟩,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨L',inst,_,_,_,_,_,_,M',s,_,_,hp⟩
    exact only_two hk hB M' hK (hc γ g₀ (lt_min_iff.mp g₁).2) s 0 B p hB le_rfl hp
  · rintro (rfl|rfl)
    · exact attained hB a
    · exact attained hB c
end
end OR03.Timing
