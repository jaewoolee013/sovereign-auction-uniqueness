import OR03Observed
import OR03Three
import OR03Five
import ProofCheck
import OR03LimitSync
import OR03Count
import OR03TimingStrict
import OR03Limit

/-! Two fixed prescriptions for refinement. Actual finite equilibria are in
the original Markov predicate. The continuous counterpart is a marginal book.
The information comparison is OR03.Timing.exact_comparison. -/
open MeasureTheory OR01 OR02
noncomputable section
namespace OR03
open Full Full.ContinuousDebt

theorem fixed_economy {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B)
    (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10) {h : ℝ}
    (mesh : Limit.MeshLE (Set.range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20) :
    ∃ H L, StablePair B hB h H L ∧ Tracks B hB H h true ∧ Tracks B hB L h false ∧
      (0 ≤ 8 - z B (8 - 7*h) ∧ 8 - z B (8 - 7*h) ≤ 8*h ∧
      action B L 1 (idx B (8 - 7*h)) = d false 1 8 ∧ d false 1 8 = true ∧
      gbond (action B L) 1 (idx B (8 - 7*h)) = Q false 1 8) := by
  obtain ⟨H,L,a⟩ := any_mesh hB h0 hT mesh hs
  exact ⟨H,L,a,synchronized hB h0 hT mesh hs a⟩

theorem raw_fine {κ : ℝ} (hk : 0 < κ) :
    ∃ η > 0, ∀ (m : ℕ) (B : Fin (m+2) → ℝ) (hB : StrictMono B), B 0 = 0 →
      B (Fin.last (m+1)) = 10 → Limit.MeshLE (Set.range B) η →
      let R := FiniteDebt.economy B hB
      let M := Raw.iid κ (m+1)
      (∃ VR VD, ∃ (q : Fin 2 → Fin (m+2) → Quotes (Fin (m+2))), ∃ o,
        R.Markov cost M id VR VD (fun _ _ => true) (fun _ _ => 1) q o) ∧
      ∃ V D, ∀ (L : Type) [Fintype L] VR VD act P
        (q : Fin 2 → Fin (m+2) → Quotes L) o, R.Markov cost M id VR VD act P q o →
        VR = V ∧ VD = D ∧
        (∀ s b, act s b = true ∧ P s b = 1 ∧ VD s < VR s b) ∧
        (∀ s b, OR02.law M (o s b) = Raw.distPolicy R id κ VR s b) ∧
        (∀ s b t, 0 < t → t ≤ 10 → (q s b).bid.IsPriceAt t (4/5)) := by
  obtain ⟨η,hη,g⟩ := raw_on_menus hk
  refine ⟨η,hη,?_⟩
  intro m B hB h0 hT hm R M
  have hN := g m B hB h0 hT hm
  have reg := regular_raw hB h0 hT
  let p := (Raw.up_contraction reg κ).fixedPoint _
  refine ⟨Raw.large_exists reg hk hN,p.1,p.2,?_⟩
  intro L inst VR VD act P q o E
  obtain ⟨v,rep,pol,pr⟩ := Raw.large_identified reg hk hN E
  refine ⟨congrArg Prod.fst v,congrArg Prod.snd v,rep,pol,?_⟩
  intro s i t ht hu
  exact pr s i (Fin.last (m+1)) t ht (show t ≤ B (Fin.last (m+1)) by rwa [hT])

end OR03
