import OR03Odds
import OR03Count

/-! The very same outcomes satisfy all the trading conditions, strict economic
choice almost surely, and the indicated conditional issuance probability. -/
open MeasureTheory OR01 OR02
noncomputable section
namespace OR03.Timing

def SeenBand (κ b : ℝ) (hb : 0 < b) (u : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ t ∈ Set.Ioo l r, ∃ D V Q,
    After (law κ) b hb u t D V Q (bids hb t) (opening b t u D V) (policy b t u V) ∧
    ∀ s i, (∀ᵐ ε ∂law κ,
        v0 b u V i + ε 0 ≠ v1 b u t V i + ε 1 ∧
        payoff (Stage hb V Q s i) u (bids hb t) () ε (policy b t u V s i ε) ≠ D s) ∧
      ∀ x, 0 < x → x ≤ b →
        (law κ).real {ε | ε ∈ opening b t u D V s i ∧ x ≤ (policy b t u V s i ε).sold ()} /
          Q s i = Real.exp (κ * v1 b u t V i) /
            (Real.exp (κ * v0 b u V i) + Real.exp (κ * v1 b u t V i))

lemma witnessed {κ b l r : ℝ} {u : ℝ → ℝ} (hk : 0 < κ) (hb : 0 < b)
    (H : InBand (law κ) b u l r) : SeenBand κ b hb u l r := by
  obtain ⟨t,ht,D,V,Q,e⟩ := H
  have g := implement hk hb e
  refine ⟨t,ht,D,V,Q,g,fun s i => ⟨?_,fun _ hx hxb => unit_given_repayment hk e s i hx hxb⟩⟩
  filter_upwards [strict_ae hk (D s) (v0 b u V i) (v1 b u t V i)] with ε h
  refine ⟨h.1,?_⟩
  rw [gross hb (g.clears s i ε)]
  exact (pick_opt _ _ _).trans_ne h.2

theorem information_timing {κ : ℝ} (hk : 0 < κ) :
    let b := 1000 * K (law κ) + 1
    ∃ hb : 0 < b, ∃ η > 0, ∀ γ, 0 ≤ γ → γ < η →
      let u := crra γ
      ActivePre (law κ) b hb u true (2/5) ∧ ActivePre (law κ) b hb u false (4/5) ∧
      (∀ p, PrePrice κ b hb u p ↔ p = 2/5 ∨ p = 4/5) ∧
      SeenBand κ b hb u (3/10) (1/2) ∧ SeenBand κ b hb u (1/2) (7/10) ∧
        SeenBand κ b hb u (7/10) (4/5) := by
  intro b
  have nn : 0 ≤ K (law κ) := K_nn
  have hb : 0 < b := by unfold b; linarith
  have hK : K (law κ) ≤ b / 1000 := by unfold b; linarith
  obtain ⟨η,hη,H⟩ := timing_for_debt hk hb hK
  obtain ⟨τ,hτ,hc⟩ := crra_close (A := 1+2*b) (by linarith) (η := b/1000) (by positivity)
  refine ⟨hb,min η τ,lt_min hη hτ,fun γ g₀ g₁ => ?_⟩
  obtain ⟨e,f,h₁,h₂,h₃⟩ := H γ g₀ (lt_min_iff.mp g₁).1
  have a := active hk hb e
  have c := active hk hb f
  refine ⟨a,c,fun p => ⟨?_,?_⟩,witnessed hk hb h₁,witnessed hk hb h₂,witnessed hk hb h₃⟩
  · rintro ⟨L',inst,_,_,_,_,_,_,M',s,_,_,hp⟩
    exact only_two hk hb M' hK (hc γ g₀ (lt_min_iff.mp g₁).2) s 0 b p hb le_rfl hp
  · rintro (rfl|rfl)
    · exact attained hb a
    · exact attained hb c

end OR03.Timing
