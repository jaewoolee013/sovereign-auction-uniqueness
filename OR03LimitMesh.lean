import OR03Limit

/-! Mesh refinement, exact prices, and the one-sided tie convention. -/
open Filter Topology
namespace OR03.Limit
noncomputable section

def MeshLE (D : Set ℝ) (h : ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a < b → (∀ x ∈ D, x ≤ a ∨ b ≤ x) → b - a ≤ h

def LeftNet (D : Set ℝ) (h : ℝ) : Prop :=
  ∀ b ∈ Set.Icc (0 : ℝ) 10, ∃ z ∈ D, z ≤ b ∧ b - z ≤ h

variable {D : Set ℝ} {h : ℝ}

lemma mesh_net (a : Admissible D) (f : D.Finite) (m : MeshLE D h) (hp : 0 ≤ h) :
    LeftNet D h := by
  classical
  intro b hb
  have fl := f.subset (show D ∩ Set.Iic b ⊆ D from Set.inter_subset_left)
  have fr := f.subset (show D ∩ Set.Ici b ⊆ D from Set.inter_subset_left)
  obtain ⟨u, hu, hmax⟩ := fl.toFinset.exists_max_image id
    ⟨0, fl.mem_toFinset.mpr ⟨a.zero, hb.1⟩⟩
  obtain ⟨v, hv, hmin⟩ := fr.toFinset.exists_min_image id
    ⟨10, fr.mem_toFinset.mpr ⟨a.ten, hb.2⟩⟩
  obtain ⟨ud, (ub : u ≤ b)⟩ := fl.mem_toFinset.mp hu
  obtain ⟨vd', (bv : b ≤ v)⟩ := fr.mem_toFinset.mp hv
  refine ⟨u, ud, ub, ?_⟩
  rcases ub.eq_or_lt with e | l
  · simpa [e] using hp
  have gap : ∀ x ∈ D, x ≤ u ∨ v ≤ x := by
    intro x hx
    rcases le_total x b with h₁|h₂
    · exact Or.inl (hmax x (fl.mem_toFinset.mpr ⟨hx, h₁⟩))
    · exact Or.inr (hmin x (fr.mem_toFinset.mpr ⟨hx, h₂⟩))
  exact (sub_le_sub_right bv _).trans (m u ud v vd' (l.trans_le bv) gap)

lemma net_mesh (a : Admissible D) (l : LeftNet D h) : MeshLE D h := by
  intro x hx y hy hxy gap
  have hp : 0 ≤ h := by
    obtain ⟨z, _, h₁, h₂⟩ := l x (a.bounds hx)
    linarith
  by_contra! h'
  let b := (x + h + y)/2
  have b₁ : x + h < b := by unfold b; linarith
  have b₂ : b < y := by unfold b; linarith
  obtain ⟨z, hz, h₁, h₂⟩ := l b ⟨by linarith [(a.bounds hx).1], b₂.le.trans (a.bounds hy).2⟩
  rcases gap z hz with h₃|h₃ <;> linarith

def regular (n : ℕ) : Set ℝ :=
  (fun j : ℕ => 10 * (j : ℝ) / ((n+1 : ℕ) : ℝ)) '' {i | i ≤ n+1}

/-- Nonvacuity: an explicit example of shrinking maximum gaps. -/
theorem regular_grid (n : ℕ) :
    (regular n).Finite ∧ Admissible (regular n) ∧ MeshLE (regular n) (10 / ((n+1 : ℕ) : ℝ)) := by
  have hp : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have a : Admissible (regular n) := by
    refine ⟨⟨0, Nat.zero_le _, by simp⟩, ⟨n+1, by simp, ?_⟩, ?_⟩
    · exact mul_div_cancel_right₀ _ hp.ne'
    · rintro b ⟨i, hi, rfl⟩
      have hle : (i : ℝ) ≤ ((n+1 : ℕ) : ℝ) := Nat.cast_le.mpr hi
      exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  refine ⟨(Set.finite_le_nat _).image _, a, net_mesh a ?_⟩
  intro b hb
  let r := b * ((n+1 : ℕ) : ℝ) / 10
  have h₁ : 0 ≤ r := by unfold r; exact div_nonneg (mul_nonneg hb.1 hp.le) (by norm_num)
  have h₂ : r ≤ ((n+1 : ℕ) : ℝ) := by
    unfold r; linarith [mul_le_mul_of_nonneg_right hb.2 hp.le]
  refine ⟨_, ⟨⌊r⌋₊, Nat.floor_le_of_le h₂, rfl⟩, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · have := Nat.floor_le h₁; unfold r at this; linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    have := Nat.lt_floor_add_one r; unfold r at this; linarith

theorem regular_shrinks : Tendsto (fun n : ℕ => 10 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- All quantity choices, prices and likelihoods on these paths are already
    identical to the continuum ones. Repayment and the bond need convergence
    when the inherited debt is approximated. At a tie, approximate from below. -/
theorem refining
    (G : ℕ → Set ℝ) (η : ℕ → ℝ)
    (adm : ∀ n, Admissible (G n)) (fin : ∀ n, (G n).Finite)
    (mesh : ∀ n, MeshLE (G n) (η n)) (pos : ∀ n, 0 ≤ η n)
    (hη : Tendsto η atTop (𝓝 0)) (high : Bool) :
    (∀ n, Equilibrium (G n) (candidate high)) ∧
    Equilibrium (Set.Icc 0 10) (candidate high) ∧
    ∀ b ∈ Set.Icc (0 : ℝ) 10, ∃ z : ℕ → ℝ,
      (∀ n, z n ∈ G n ∧ z n ≤ b ∧ b - z n ≤ η n) ∧
      Tendsto z atTop (𝓝 b) ∧
      Tendsto (fun n => (candidate high).R (z n)) atTop (𝓝 ((candidate high).R b)) ∧
      ∀ s, (∀ᶠ n in atTop, (candidate high).d s (z n) = (candidate high).d s b ∧
        (candidate high).Q s (z n) = (candidate high).Q s b) ∧
        Tendsto (fun n => (candidate high).V s (z n)) atTop (𝓝 ((candidate high).V s b)) := by
  refine ⟨fun n => exactEquilibrium (adm n) high, continuum high, fun b hb => ?_⟩
  choose z hz using fun n => mesh_net (adm n) (fin n) (mesh n) (pos n) b hb
  have ht : Tendsto z atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => b - η n) (by simpa using (tendsto_const_nhds (x:=b)).sub hη)
      tendsto_const_nhds (fun n => ?_) (fun n => (hz n).2.1)
    dsimp; linarith [(hz n).2.2]
  have hr : Tendsto (fun n => vr high (z n)) atTop (𝓝 (vr high b)) := tendsto_const_nhds.sub ht
  refine ⟨z, hz, ht, hr, fun s => ?_⟩
  have hd : ∀ᶠ n in atTop, repays high s (z n) = repays high s b := by
    by_cases h : vd s ≤ vr high b
    · filter_upwards with n
      have h' : vd s ≤ vr high (z n) := h.trans (sub_le_sub_left (hz n).2.1 _)
      simp [repays, h, h']
    · filter_upwards [hr.eventually (gt_mem_nhds (not_le.mp h))] with n hn
      have h' : vr high (z n) < vd s := hn
      simp [repays, h, not_le.mpr h']
  constructor
  · filter_upwards [hd] with n hn
    simp only [candidate, hn, and_self]
  · change Tendsto (fun n => if repays high s (z n) = true then vr high (z n) else vd s)
      atTop (𝓝 (if repays high s b = true then vr high b else vd s))
    by_cases e : repays high s b = true
    · simp only [ite_eq_left e]
      apply hr.congr'
      filter_upwards [hd] with n hn
      simp [hn, e]
    · simp only [ite_eq_right e]
      apply tendsto_const_nhds.congr'
      filter_upwards [hd] with n hn
      simp [hn, e]

end
end OR03.Limit
