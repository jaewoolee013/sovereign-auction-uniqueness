import OR03ThreeGrid
import OR03ExtraLimit

/-! A third branch on all admissible fine grids and on the interval, with
uniform error bounds and a common positive-price initial segment. -/
open MeasureTheory Set Filter Topology
namespace OR03.Full.Extra
open ContinuousDebt
noncomputable section

def cut : ℝ := (174 - Real.sqrt 14182)/13

lemma cut_eq : cut ∈ Icc (4:ℝ) (43/10) ∧ residual cut = 0 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14182)
  have z := Real.sqrt_nonneg 14182
  have a : 119 < Real.sqrt 14182 := by nlinarith
  have b : Real.sqrt 14182 < 120 := by nlinarith
  unfold residual cut
  exact ⟨⟨by linarith,by linarith⟩,by nlinarith⟩

theorem persistent_three :
    Equilibrium (solution true) ∧ Equilibrium (solution false) ∧ Equilibrium (profile cut) ∧
    nextDefault (solution true) = 0 ∧ nextDefault (solution false) = 3/10 ∧
    nextDefault (profile cut) = (18-cut)/20 ∧ 13/20 < (18-cut)/20 ∧
    (∀ s, (profile cut).rule s 0 = true) ∧
    (∀ a b, 0 ≤ a → a < b → b ≤ 10 → 0 < ν.real {x | (profile cut).issue x ∈ Ioo a b}) ∧
    (∀ t ∈ Ioc (0:ℝ) 10, 1/2 ≤ ν.real {x | t ≤ (profile cut).issue x} ∧
      6/25 ≤ (solution true).rate t - (solution false).rate t ∧
      117/500 ≤ (solution false).rate t - (profile cut).rate t ∧
      (t ≤ 1 → 1/5 ≤ (profile cut).rate t) ∧ (cut+4 ≤ t → (profile cut).rate t = 0)) ∧
    ∀ (n : ℕ) (B : Fin (n+2) → ℝ) (hB : StrictMono B), B 0 = 0 →
      B (Fin.last (n+1)) = 10 → ∀ h, Limit.MeshLE (range B) h → (0 ≤ h ∧ h ≤ 1/20) →
      ∃ H L c, Three B hB cut h H L c := by
  obtain ⟨a,b,c,d⟩ := continuousThird cut_eq.1 cut_eq.2
  obtain ⟨u,v,_,m,p⟩ := fullMultiplicity
  exact ⟨u,v,a,defaultGap.1,defaultGap.2,b,by linarith [cut_eq.1.2],c,m true,
    fun t ht => ⟨d t ht,(p t ht).2,rate_gap cut_eq.1 ht,
      fun h => front cut_eq.1 ⟨ht.1,h⟩,zeroTail cut_eq.1⟩,
    fun _ _ hb h0 hT _ => three_grid cut_eq.1 cut_eq.2 hb h0 hT⟩

theorem all_refinements {m : ℕ → ℕ} (G : ∀ i, Fin (m i+2) → ℝ)
    (η : ℕ → ℝ) (inc : ∀ i, StrictMono (G i)) (bot : ∀ i, G i 0 = 0)
    (top : ∀ i, G i (Fin.last (m i+1)) = 10)
    (mesh : ∀ i, Limit.MeshLE (range (G i)) (η i)) (pos : ∀ i, 0 ≤ η i)
    (hη : Tendsto η atTop (𝓝 0)) :
    ∃ H L c : ℕ → ℝ, Tendsto H atTop (𝓝 (4417/100)) ∧ Tendsto L atTop (𝓝 40) ∧
      Tendsto c atTop (𝓝 cut) ∧
      (∀ᶠ i in atTop, Three (G i) (inc i) cut (η i) (H i) (L i) (c i)) ∧
      ∀ x ∈ Icc (0:ℝ) 10, Tendsto (fun i => z (G i) x) atTop (𝓝 x) := by
  classical
  obtain ⟨_,_,H,L,hH,hL,ev,cv⟩ := refine_to_continuum G η inc bot top mesh pos hη
  have select (i : ℕ) : ∃ c, η i ≤ 1/20 →
      ∀ H L, StablePair (G i) (inc i) (η i) H L → Three (G i) (inc i) cut (η i) H L c := by
    by_cases hi : η i ≤ 1/20
    · have hy := floor_approx (inc i) (bot i) (top i) (mesh i) ⟨pos i,hi⟩
      obtain ⟨_,_,c,_,impl,e,r,g,p⟩ :=
        three_grid cut_eq.1 cut_eq.2 (inc i) (bot i) (top i) (mesh i) ⟨pos i,hi⟩
      refine ⟨c,fun _ H L pair => ⟨pair,impl,e,r,g,?_⟩⟩
      intro t ht
      obtain ⟨_,_,_,_,_,_,hL',_⟩ := pair
      obtain ⟨err,_,front'⟩ := p t ht
      have lo := (abs_le.mp (price_low (inc i) (bot i) (top i) hy hL' ht)).1
      exact ⟨err,by linarith [(abs_le.mp err).2,rate_gap cut_eq.1 ht],front'⟩
    · exact ⟨0,fun u => False.elim (hi u)⟩
  choose c hc using select
  have ee : ∀ᶠ i in atTop, Three (G i) (inc i) cut (η i) (H i) (L i) (c i) := by
    filter_upwards [ev,hη.eventually (ge_mem_nhds (show (0:ℝ) < 1/20 by norm_num))] with i e f
    exact hc i f _ _ e
  refine ⟨H,L,c,hH,hL,?_,ee,cv⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun i => 6*η i) atTop (𝓝 0) := by simpa using hη.const_mul 6
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (ee.mono (fun _ u => by
    rw [Real.norm_eq_abs]; exact u.2.2.1)) hh

end
end OR03.Full.Extra
