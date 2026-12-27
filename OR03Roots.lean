import OR03Scalar
import OR03FloorLaw
import OR03GridFullDefs
import OR03LimitMesh

/-! Applying the order argument to every mesh, with no restriction on adjacent ratios. -/
open MeasureTheory Set Filter Topology
namespace OR03.Full
noncomputable section
variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {h : ℝ}

include hB h0 hT in
lemma menu : Limit.Admissible (range B) := by
  refine ⟨⟨_,h0⟩,⟨_,hT⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨FiniteDebt.bounds_zero hB h0 j,FiniteDebt.bounds_ten hB hT j⟩

include hB h0 hT in
lemma floor_approx (mesh : Limit.MeshLE (range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20) :
    Approx (z B) h := by
  refine ⟨z_mono hB, ?_,hs⟩
  intro x hx
  obtain ⟨_,⟨j,rfl⟩,hj,he⟩ := Limit.mesh_net (menu hB h0 hT) (finite_range B) mesh hs.1 x hx
  have lo : B j ≤ z B x := hB.monotone (le_idx B hj)
  exact ⟨FiniteDebt.bounds_zero hB h0 _,idx_le h0 hx.1,by linarith⟩

lemma root_iff (B : Fin (n+2) → ℝ) (K : ℝ) :
    Root B (w B) K ↔ response (z B) (K-32) = K-32 := by
  unfold Root response highValue loss excess
  rw [expect_floor B (fun x => if K-32 < x then x else 0),
    expect_floor B (fun x => max (x-(K-32)) 0), expect_floor B (fun x => x)]
  constructor <;> intro he <;> linarith

include hB hT in
lemma high_root (hp : 42 ≤ highValue (z B)) :
    Root B (w B) (highValue (z B)) := by
  rw [root_iff]
  have hu : ∀ x, z B x ≤ highValue (z B) - 32 :=
    fun x => (FiniteDebt.bounds_ten hB hT _).trans (by linarith)
  have l : loss (z B) (highValue (z B)-32) = 0 := by
    simp only [loss, fun x => not_lt.mpr (hu x), ↓reduceIte, expect_const]
  have e : excess (z B) (highValue (z B)-32) = 0 := by
    simp only [excess,fun x => max_eq_right (sub_nonpos.mpr (hu x)),expect_const]
  unfold response
  rw [l,e]
  ring

include hB h0 hT in
theorem roots (mesh : Limit.MeshLE (range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20) :
    ∃ H L, Root B (w B) H ∧ Root B (w B) L ∧ 42 < H ∧ 79/2 ≤ L ∧ L ≤ 81/2 ∧
      |H - 4417/100| ≤ 23/5*h ∧ |L - 40| ≤ 7*h := by
  have hy := floor_approx hB h0 hT mesh hs
  obtain ⟨c,hc,hc',he⟩ := low_root hy
  obtain ⟨a,b⟩ := high_near hy
  have hH : 42 < highValue (z B) := by linarith [hs.2]
  refine ⟨_,c+32,high_root hB hT hH.le,?_,hH,by linarith [hc.1],by linarith [hc.2],?_,?_⟩
  · rwa [root_iff,add_sub_cancel_right]
  · rw [abs_le]; constructor <;> linarith [hs.1]
  · rwa [show c + 32 - 40 = c - 8 by ring]

/-- A fixed target law is pushed forward on each grid. The two intercepts and
    the issue chosen at every private target converge with explicit error. -/
theorem roots_limit {m : ℕ → ℕ} (G : ∀ i, Fin (m i+2) → ℝ)
    (η : ℕ → ℝ) (inc : ∀ i, StrictMono (G i)) (bot : ∀ i, G i 0 = 0)
    (top : ∀ i, G i (Fin.last (m i+1)) = 10)
    (mesh : ∀ i, Limit.MeshLE (range (G i)) (η i)) (pos : ∀ i, 0 ≤ η i)
    (hη : Tendsto η atTop (𝓝 0)) :
    ∃ H L : ℕ → ℝ, Tendsto H atTop (𝓝 (4417/100)) ∧ Tendsto L atTop (𝓝 40) ∧
      (∀ᶠ i in atTop, Root (G i) (w (G i)) (H i) ∧ Root (G i) (w (G i)) (L i) ∧
        42 < H i ∧ 79/2 ≤ L i ∧ L i ≤ 81/2 ∧
        |H i - 4417/100| ≤ 23/5*η i ∧ |L i - 40| ≤ 7*η i) ∧
      ∀ x ∈ Icc (0:ℝ) 10, Tendsto (fun i => z (G i) x) atTop (𝓝 x) := by
  classical
  have choose_pair (i : ℕ) : ∃ H L, (η i ≤ 1/20 → Root (G i) (w (G i)) H ∧
        Root (G i) (w (G i)) L ∧ 42 < H ∧ 79/2 ≤ L ∧ L ≤ 81/2 ∧
        |H - 4417/100| ≤ 23/5*η i ∧ |L - 40| ≤ 7*η i) := by
    by_cases hi : η i ≤ 1/20
    · obtain ⟨H,L,e⟩ := roots (inc i) (bot i) (top i) (mesh i) ⟨pos i,hi⟩
      exact ⟨H,L,fun _ => e⟩
    · exact ⟨0,0,fun a => (hi a).elim⟩
  choose H L hHL using choose_pair
  have hev := hη.eventually (ge_mem_nhds (show (0:ℝ) < 1/20 by norm_num))
  have cv {f : ℕ → ℝ} {b c : ℝ} (hf : ∀ᶠ i in atTop, |f i-b| ≤ c*η i) :
      Tendsto f atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun i => dist_nonneg)
      (by simpa only [Real.dist_eq] using hf)
      (by simpa using (tendsto_const_nhds (x:=c)).mul hη)
  refine ⟨H,L,cv (c := 23/5) ?_,cv (c := 7) ?_,hev.mono (fun i hi => hHL i hi),?_⟩
  · exact hev.mono fun i hi => (hHL i hi).2.2.2.2.2.1
  · exact hev.mono fun i hi => (hHL i hi).2.2.2.2.2.2
  intro x hx
  apply cv (c := 1)
  filter_upwards [hev] with i hi
  obtain ⟨_,a,b⟩ := (floor_approx (inc i) (bot i) (top i) (mesh i) ⟨pos i,hi⟩).floor x hx
  rw [abs_of_nonpos (sub_nonpos.mpr a)]
  linarith
end
end OR03.Full
