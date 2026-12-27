import OR03Menu
import OR03LimitPrice

/-! Fixed target process. A horizon-independent probability of default and a
uniform statement about all executed units, together with actual Markov witnesses. -/
open MeasureTheory Set Filter Topology Finset
namespace OR03.Full
open ContinuousDebt
noncomputable section

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {h : ℝ}

/-- Probability of default next period, conditional on a reached auction.
    Implemented identifies w with the distribution of the actual issue. -/
def next (B : Fin (n+2) → ℝ) (k : ℝ) :=
  (∑ j, w B j * ((if action B k 0 j then 0 else 1) +
    (if action B k 1 j then 0 else 1))) / 2

include hB hT in
lemma next_eq {k : ℝ} (hk : 79/2 ≤ k) : next B k = risky B (k-32)/2 := by
  rw [next,risky,expect_floor B (fun x => if k-32 < x then 1 else 0)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have ht := FiniteDebt.bounds_ten hB hT j
  congr 1
  have hs : 28 ≤ k - B j := by linarith
  by_cases hh : 32 ≤ k - B j
  · have a : ¬ k-32 < B j := by linarith
    simp [action,vd,hs,hh,a]
  · have a : k-32 < B j := by linarith
    simp [action,vd,hs,hh,a]

def StablePair (B : Fin (n+2) → ℝ) (hB : StrictMono B) (h H L : ℝ) : Prop :=
  Implemented B hB H ∧ Implemented B hB L ∧
  42 < H ∧ 79/2 ≤ L ∧ L ≤ 81/2 ∧
  |H - 4417/100| ≤ 23/5*h ∧ |L - 40| ≤ 7*h ∧
  next B H = 0 ∧ |next B L - 3/10| ≤ h/5 ∧
  (∀ t ∈ Set.Ioc (0:ℝ) 10, 1/2 ≤ sold B t ∧
    |sold B t - ν.real {x | t ≤ x}| ≤ h/20 ∧
    txn B (w B) H t = q true t ∧ |txn B (w B) L t - q false t| ≤ 9/25*h ∧
    11/50 ≤ txn B (w B) H t - txn B (w B) L t)

include hB h0 hT in
lemma stable_of_roots (mesh : Limit.MeshLE (range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20)
    {H L : ℝ} (rH : Root B (w B) H) (rL : Root B (w B) L)
    (hH : 42 < H) (hL : 79/2 ≤ L) (hu : L ≤ 81/2)
    (a : |H - 4417/100| ≤ 23/5*h) (b : |L-40| ≤ 7*h) :
    StablePair B hB h H L := by
  have hh : 79/2 ≤ H := by linarith
  refine ⟨markov_full hB h0 hT hh rH,markov_full hB h0 hT hL rL,hH,hL,hu,a,b,?_,?_,?_⟩
  · rw [next_eq hB hT hh]
    have he : ∀ x, z B x ≤ H-32 :=
      fun _ => (FiniteDebt.bounds_ten hB hT _).trans (by linarith)
    simp only [risky,fun x => not_lt.mpr (he x), ↓reduceIte,expect_const,zero_div]
  · rw [next_eq hB hT hL,abs_le]
    have e := abs_le.mp (risky_bound (floor_approx hB h0 hT mesh hs)
      (c:=L-32) (by rwa [show L-32-8 = L-40 by ring]))
    constructor <;> linarith [e.1,e.2]
  intro t ht
  obtain ⟨e,f,g,i⟩ := uniform_quotes hB h0 hT mesh hs hH.le b ht
  exact ⟨sold_half hB h0 hT ht.2,i,e,f,g⟩

include hB h0 hT in
theorem any_mesh (mesh : Limit.MeshLE (range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20) :
    ∃ H L, StablePair B hB h H L := by
  obtain ⟨H,L,rH,rL,hH,hL,hu,a,b⟩ := roots hB h0 hT mesh hs
  exact ⟨H,L,stable_of_roots hB h0 hT mesh hs rH rL hH hL hu a b⟩

theorem refine_to_continuum {m : ℕ → ℕ} (G : ∀ i, Fin (m i+2) → ℝ)
    (η : ℕ → ℝ) (inc : ∀ i, StrictMono (G i)) (bot : ∀ i, G i 0 = 0)
    (top : ∀ i, G i (Fin.last (m i+1)) = 10)
    (mesh : ∀ i, Limit.MeshLE (range (G i)) (η i)) (pos : ∀ i, 0 ≤ η i)
    (hη : Tendsto η atTop (𝓝 0)) :
    (Equilibrium (solution true) ∧ Equilibrium (solution false)) ∧
    (nextDefault (solution true) = 0 ∧ nextDefault (solution false) = 3/10) ∧
    ∃ H L : ℕ → ℝ, Tendsto H atTop (𝓝 (4417/100)) ∧ Tendsto L atTop (𝓝 40) ∧
      (∀ᶠ i in atTop, StablePair (G i) (inc i) (η i) (H i) (L i)) ∧
      ∀ x ∈ Icc (0:ℝ) 10, Tendsto (fun i => z (G i) x) atTop (𝓝 x) := by
  obtain ⟨H,L,cv,cv',hev,tg⟩ := roots_limit G η inc bot top mesh pos hη
  refine ⟨⟨equilibrium true,equilibrium false⟩,defaultGap,H,L,cv,cv',?_,tg⟩
  filter_upwards [hev,hη.eventually (ge_mem_nhds (show (0:ℝ) < 1/20 by norm_num))] with i hi hi'
  obtain ⟨a,b,c,d,e,f,g⟩ := hi
  exact stable_of_roots (inc i) (bot i) (top i) (mesh i) ⟨pos i,hi'⟩ a b c d e f g

theorem nonempty_sequence :
    ∀ᶠ i in atTop, ∃ H L, StablePair (uniform i) (uniform_menu i).1
      (10 / ((i+1:ℕ):ℝ)) H L := by
  filter_upwards [Limit.regular_shrinks.eventually (ge_mem_nhds
      (show (0:ℝ) < 1/20 by norm_num))] with i hi
  exact any_mesh (uniform_menu i).1 (uniform_menu i).2.1 (uniform_menu i).2.2.1
    (uniform_menu i).2.2.2 ⟨by positivity,hi⟩

end
end OR03.Full
