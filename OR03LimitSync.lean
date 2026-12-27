import OR03LimitPolicy
import OR03Combined

/-! One pair of finite equilibria and the matching continuous pair.
The same actual bids and sales jointly satisfy all quantitative bounds. -/
open OR02 Filter Topology MeasureTheory
namespace OR03.Full.ContinuousDebt
noncomputable section

variable {n : ℕ}

structure Tracks (B : Fin (n+2) → ℝ) (hB : StrictMono B) (k h : ℝ) (high : Bool) : Prop where
  implemented : Implemented B hB k
  continuum : Equilibrium (solution high)
  intercept : |k - K high| ≤ 7*h
  prices : Near B k h high
  state : ∀ b ∈ Set.Icc (0:ℝ) 10, ∀ s,
    |value B k s (idx B b) - R high b| ≤ 8*h ∧
    |Repeated.cont (value B k) vd (action B k) s (idx B b) - V high s b| ≤ 8*h ∧
    (8*h < |R high b - vd s| → action B k s (idx B b) = d high s b ∧
      gbond (action B k) s (idx B b) = Q high s b)
  realizations : ∃ (book : Fin 2 → Fin (n+2) → Quotes (Fin (n+2)))
    (out : Fin 2 → Fin (n+2) → Unit → (Fin (n+2) → ℝ) → Outcome (Fin (n+2)) (Fin (n+2))),
    (FiniteDebt.economy B hB).Markov cost (targetLaw B) id (value B k) vd
        (action B k) (gbond (action B k)) book out ∧
    (∀ s i t, 0 < t → t ≤ 10 → (book s i).bid.IsPriceAt t (txn B (w B) k t)) ∧
    (∀ s i j, law (targetLaw B) (out s i) () j = w B j ∧ 0 < w B j) ∧
    ∀ s b, b ∈ Set.Icc (0:ℝ) 10 → ∀ x ∈ Set.Icc (0:ℝ) 10,
      let i := idx B b
      let o := out s i () (shockVec B x)
      o.debt = idx B x ∧ |B o.debt - x| ≤ h ∧
      |cash (book s i) o - rev high x| ≤ 22/5*h ∧
      |payoff (stage B hB k s i) id (book s i) () (shockVec B x) o - chosenPay high b x| ≤ 57/5*h

variable {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0) (hT : B (Fin.last (n+1)) = 10)
  {k h H L : ℝ} {high : Bool}

include h0 hT

lemma track (hy : Approx (z B) h) (hp : Near B k h high)
    (hk : |k - K high| ≤ 7*h) (impl : Implemented B hB k) : Tracks B hB k h high := by
  refine ⟨impl, equilibrium high, hk, hp, fun b hb s =>
    ⟨state_error hy hk hb,V_error hy hk hb s,decision_away hy hk hb s⟩,?_⟩
  obtain ⟨book,out,mark,_,real,wt,qa,_⟩ := impl
  refine ⟨book,out,mark,qa,wt,fun s b hb x hx => ?_⟩
  let i := idx B b
  let o := out s i () (shockVec B x)
  have hf : Feasible (stage B hB k s i) (book s i) o :=
    (mark.auction s i).clears () (shockVec B x)
  have hq := fun t (ht : t ∈ Set.Ioc (0:ℝ) 10) => qa s i t ht.1 ht.2
  have ho : o.debt = idx B x := real s i x hx
  have he : |B o.debt - x| ≤ h := by
    rw [ho]; change |z B x - x| ≤ h
    obtain ⟨_,lo,up⟩ := hy.floor x hx
    rw [abs_of_nonpos (sub_nonpos.mpr lo)]; linarith
  exact ⟨ho,he,cash_approx hB h0 hT hq hp hy hf hx ho,
    payoff_approx hB h0 hT hb hx hq hp hy hk hf ho⟩

/-- The same pair as in the sequence theorem. h may be the maximal gap.
This supplies convergence of realized outcomes with no additional selection
of fixed points or additional hypothesis on the mesh. -/
theorem synchronized (mesh : Limit.MeshLE (Set.range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20)
    (pair : StablePair B hB h H L) :
    Tracks B hB H h true ∧ Tracks B hB L h false ∧
    (0 ≤ 8 - z B (8 - 7*h) ∧ 8 - z B (8 - 7*h) ≤ 8*h ∧
      action B L 1 (idx B (8 - 7*h)) = d false 1 8 ∧ d false 1 8 = true ∧
      gbond (action B L) 1 (idx B (8 - 7*h)) = Q false 1 8) := by
  obtain ⟨iH,iL,hH,_,_,dh,dl,_⟩ := pair
  have hy := floor_approx hB h0 hT mesh hs
  obtain ⟨ph,pl⟩ := near_pair hB h0 hT mesh hs hH.le dl
  have hh : |H - K true| ≤ 7*h := le_trans dh (by linarith [hs.1])
  exact ⟨track hB h0 hT hy ph hh iH,track hB h0 hT hy pl dl iL,decision_tie hy dl⟩

end
end OR03.Full.ContinuousDebt
