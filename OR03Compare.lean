import OR03Post
import OR03Timing

/-! Comparisons for the same primitive economy. The pre-observation price restriction
    applies to arbitrary finite bid books, not only the displayed equilibria. -/
open MeasureTheory OR01 OR02
noncomputable section
namespace OR03.Timing
variable {κ b t : ℝ} {V Q : Val} {u : ℝ → ℝ} {D : I → ℝ}
variable {L : Type} [Fintype L]

lemma support_all (hκ : 0 < κ) (v : I → ℝ) (j : I) : 0 < choiceLaw (law κ) v j := by
  unfold law I
  rw [choiceLaw_gumbel hκ 1]
  exact logit_pos _ _ _

lemma price_trade (hκ : 0 < κ) (hb : 0 < b) {s i : I} {q : Quotes L}
    {o : Unit → Shock → Outcome I L} (H : SourceEquilibrium (Stage hb V Q s i) (law κ) u q o) :
    0 < (law κ).real {ε | (o () ε).debt = 1} ∧
    ∀ x, 0 < x → x ≤ b → q.bid.IsPriceAt x (δ * ((Q 0 1 + Q 1 1)/2)) := by
  obtain ⟨p,hp,hq,_⟩ := source_to_grid (gumbel_noTies hκ) (support_all hκ) H
  have pos : 0 < OR02.law (law κ) o () 1 := (hp.policy () 1).symm ▸ support_all hκ _ _
  refine ⟨pos,fun x hx hxb => ?_⟩
  have hu : units (Stage hb V Q s i) 1 = b := by
    rw [units_issue _ (coarse_issue delta_pos hb s i 1),coarse_resid,sub_zero]
    rfl
  have h1 := (hq 1 x (by rw [hu,coarse_inc1,abs_of_pos hb]; linarith) (by rwa [hu])).1
    (coarse_issue delta_pos hb s i 1)
  have e := hp.zero_profit 1
  simp only [Finset.univ_unique, Finset.sum_singleton, coarse_accept1, coarse_EQ] at e
  change p 1 * (1 * OR02.law (law κ) o () 1) =
    δ * (1 * (OR02.law (law κ) o () 1 * ((Q 0 1 + Q 1 1)/2))) at e
  have hh : p 1 = δ * ((Q 0 1 + Q 1 1)/2) := by
    apply mul_right_cancel₀ pos.ne'
    linarith
  rwa [← hh]

def ActivePre (M : Measure Shock) (b : ℝ) (hb : 0 < b) (u : ℝ → ℝ)
    (low : Bool) (t : ℝ) : Prop :=
  ∃ (r D : I → ℝ) (q : I → I → Quotes I)
    (o : I → I → Unit → Shock → Outcome I I),
    (coarse β δ (b+1) b delta_pos hb).Markov (cost b) M u (fun _ => r) D
      (before low) (bond (before low)) q o ∧
    (∀ s i, (before low s i = true → D s < r i) ∧ (before low s i = false → r i < D s)) ∧
    ∀ s, before low s 0 = true ∧ 0 < M.real {ε | (o s 0 () ε).debt = 1} ∧
      ∀ x, 0 < x → x ≤ b → (q s 0).bid.IsPriceAt x t

lemma active (hκ : 0 < κ) (hb : 0 < b) {low : Bool} (H : Pre (law κ) b hb u low t) :
    ActivePre (law κ) b hb u low t := by
  obtain ⟨r,D',q,o,Hm,Hr,Ht⟩ := H
  refine ⟨r,D',q,o,Hm,Hr,fun s => ?_⟩
  obtain ⟨h,h'⟩ := price_trade hκ hb (Hm.auction s 0)
  refine ⟨by simp [before],h,fun x hx hxb => ?_⟩
  have hq := h' x hx hxb
  rwa [← Ht s 0 x _ hx hxb hq]

/-- The middle interval is impossible under a pure pre-observation decision,
    irrespective of which equilibrium or allocation supports a bid. -/
theorem pre_prices (hκ : 0 < κ) (hb : 0 < b)
    {d : I → I → Bool} {q : I → I → Quotes L}
    {o : I → I → Unit → Shock → Outcome I L}
    (H : (coarse β δ (b+1) b delta_pos hb).Markov (cost b) (law κ) u V D d Q q o)
    (s i : I) (x p : ℝ) (hx : 0 < x) (hxb : x ≤ b) (hp : (q s i).bid.IsPriceAt x p) :
    p = 0 ∨ p = 2/5 ∨ p = 4/5 := by
  have e := hp.unique ((price_trade hκ hb (H.auction s i)).2 x hx hxb)
  have v (j : I) : Q j 1 = if d j 1 then 1 else 0 := by
    rw [H.lender]
    simp [coarse]
  rw [e,v 0,v 1]
  split_ifs <;> norm_num [δ]

def Compared (M : Measure Shock) (b : ℝ) (hb : 0 < b) (u : ℝ → ℝ) : Prop :=
  ActivePre M b hb u true (2/5) ∧ ActivePre M b hb u false (4/5) ∧
  Band M b hb u (3/10) (1/2) ∧ Band M b hb u (1/2) (7/10) ∧ Band M b hb u (7/10) (4/5)

theorem actual_comparison {κ : ℝ} (hκ : 0 < κ) :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ η > 0, ∀ γ, 0 ≤ γ → γ < η → Compared (law κ) b hb (crra γ) := by
  obtain ⟨b',hb,η,hη,H⟩ := timing_triple hκ
  refine ⟨b',hb,η,hη,fun γ g₀ g₁ => ?_⟩
  obtain ⟨a,c,e,f,g⟩ := H γ g₀ g₁
  exact ⟨active hκ hb a,active hκ hb c,liftBand hκ hb e,liftBand hκ hb f,liftBand hκ hb g⟩

end OR03.Timing
