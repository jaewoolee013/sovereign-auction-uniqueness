import OR02SmoothTools
import OR02Grid

/-!
# O-R02, how much the zero-profit condition of the paper matters

`SourceEquilibrium` asks for zero expected profit on every unit, as the paper does. If zero profit is
asked only of whole lots (what a lot earns on average over the units of it that are accepted), then
lots that bundle several increments of debt become possible.

* `pooled_lot`: with one-period debt and logit shocks there is always an equilibrium in this weaker
  sense in which one single price is quoted for all units.
* `pooled_not_source`: it is no equilibrium of the paper as soon as there are two increments and bond
  values fall with debt.
-/

open Finset MeasureTheory Filter Topology

namespace OR02

open OR01

/-- One lot of size `T` at price `c`, and no sell offers. -/
def pool (c T : ℝ) (hT : 0 ≤ T) : Quotes Unit :=
  ⟨⟨fun _ => c, fun _ => T, fun _ => hT⟩, ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩⟩

variable {n : ℕ} {X S : Type*} [Fintype X] [Fintype S]

lemma pool_continuousOn {A B : Type*} [Fintype A] [Fintype B] {f : A → B → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ x j, ContinuousOn (fun c => f x j c) s) (a : A → ℝ) (b d : B → ℝ) :
    ContinuousOn (fun c => ∑ x, a x * ∑ j, f x j c * ((c - b j) * d j)) s := by
  have h1 : ∀ x j, ContinuousOn (fun c => f x j c * ((c - b j) * d j)) s := fun x j =>
    (hf x j).mul (by fun_prop)
  have h2 : ∀ x, ContinuousOn (fun c => ∑ j, f x j c * ((c - b j) * d j)) s := fun x =>
    continuousOn_finsetSum _ fun j _ => h1 x j
  exact continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (h2 x)

/-- **One price for all units.** For logit shocks, any private spending and any utility that is
continuous where consumption can be, some single price earns zero expected profit on the whole lot
when the government responds optimally to every realisation of its shocks. -/
theorem pooled_lot {E : Economy (Fin (n + 1)) X S} (hl : E.lam = 1) {T : ℝ} (hT : ∀ j, 0 ≤ E.debt j ∧ E.debt j ≤ T)
    (hT0 : 0 ≤ T) (hQ : ∀ j, 0 ≤ E.EQ j ∧ E.EQ j ≤ 1) (hδ : E.δ ≤ 1) {κ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : ∀ x, ContinuousOn u (Set.Icc (E.y - E.g x - E.b0) (E.y - E.g x - E.b0 + T))) :
    ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ ∃ o : X → (Fin (n + 1) → ℝ) → Outcome (Fin (n + 1)) Unit,
      (∀ j, E.debt j - E.resid ≤ (pool c T hT0).bid.total) ∧
      (∀ x ε, Feasible E (pool c T hT0) (o x ε)) ∧
      (∀ x ε o', Feasible E (pool c T hT0) o' →
        payoff E u (pool c T hT0) x ε o' ≤ payoff E u (pool c T hT0) x ε (o x ε)) ∧
      ∑ x, E.μ x * ∫ ε, (c - E.δ * E.EQ (o x ε).debt) * (o x ε).sold () ∂(Measure.pi fun _ => gumbel κ) = 0 := by
  have hr := one_resid (E := E) hl
  set v : ℝ → X → Fin (n + 1) → ℝ := fun c x j => u (E.y - E.g x - E.b0 + c * E.debt j) + E.β * E.EV j with hv
  let G : ℝ → ℝ := fun c => ∑ x, E.μ x * ∑ j, logit κ (v c x) j * ((c - E.δ * E.EQ j) * E.debt j)
  have hvc : ∀ x j, ContinuousOn (fun c => v c x j) (Set.Icc 0 1) := fun x j => by
    refine ContinuousOn.add (ContinuousOn.comp (hu x) (by fun_prop) fun c hc => ?_) continuousOn_const
    have h1 := mul_nonneg hc.1 (hT j).1
    have h2 := mul_le_mul hc.2 (hT j).2 (hT j).1 zero_le_one
    exact ⟨by linarith, by linarith⟩
  have hlc : ∀ x j, ContinuousOn (fun c => logit κ (v c x) j) (Set.Icc 0 1) := fun x j => by
    have h1 : ContinuousOn (fun c => Real.exp (κ * v c x j)) (Set.Icc 0 1) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hvc x j))
    have h2 : ContinuousOn (fun c => ∑ i, Real.exp (κ * v c x i)) (Set.Icc 0 1) :=
      continuousOn_finsetSum _ fun i _ => Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hvc x i))
    have h3 : ∀ c, ∑ i, Real.exp (κ * v c x i) ≠ 0 := fun c =>
      (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
    exact h1.div h2 fun c _ => h3 c
  have hGc : ContinuousOn G (Set.Icc 0 1) := by
    exact pool_continuousOn (f := fun x j c => logit κ (v c x) j) hlc E.μ (fun j => E.δ * E.EQ j) E.debt
  have h0 : G 0 ≤ 0 := sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (E.μ_pos x).le
    (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (logit_pos _ _ _).le
      (mul_nonpos_of_nonpos_of_nonneg (by have := mul_nonneg E.δ_pos.le (hQ j).1; linarith) (hT j).1))
  have h1 : 0 ≤ G 1 := sum_nonneg fun x _ => mul_nonneg (E.μ_pos x).le
    (sum_nonneg fun j _ => mul_nonneg (logit_pos _ _ _).le
      (mul_nonneg (by have := mul_le_mul hδ (hQ j).2 (hQ j).1 zero_le_one; linarith) (hT j).1))
  obtain ⟨c, hc, hcG⟩ := intermediate_value_Icc zero_le_one hGc ⟨h0, h1⟩
  choose J hJ hJm using fun x => exists_best (v c x)
  have hcash : ∀ o' : Outcome (Fin (n + 1)) Unit, Feasible E (pool c T hT0) o' →
      cash (pool c T hT0) o' = c * E.debt o'.debt := by
    rintro o' (⟨-, h2, h3⟩ | ⟨h2, -, -⟩)
    · have := h2.sum_eq
      simp only [univ_unique, sum_singleton, hr, sub_zero] at this
      unfold cash pool
      simp only [univ_unique, sum_singleton, zero_mul, sub_zero]
      rw [this]
    · rw [hr] at h2; exact absurd (hT _).1 (not_le.2 h2)
  have hpay : ∀ x ε o', Feasible E (pool c T hT0) o' →
      payoff E u (pool c T hT0) x ε o' = v c x o'.debt + ε o'.debt := fun x ε o' ho' => by
    unfold payoff; rw [hcash o' ho']
  have hfeas : ∀ x ε, Feasible E (pool c T hT0) ⟨J x ε, fun _ => E.debt (J x ε), fun _ => 0, c⟩ := fun x ε => by
    refine Or.inl ⟨by rw [hr]; exact (hT _).1, ⟨⟨fun _ => (hT _).1, fun _ => (hT _).2, by simp [hr], fun _ h => ?_,
      fun _ h => ?_⟩, fun h => ⟨(), rfl, ?_⟩⟩, fun _ => rfl⟩
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
    · rw [hr, sub_zero] at h; exact h
  refine ⟨c, hc.1, hc.2, fun x ε => ⟨J x ε, fun _ => E.debt (J x ε), fun _ => 0, c⟩, fun j => ?_, hfeas,
    fun x ε o' ho' => ?_, ?_⟩
  · rw [hr, sub_zero]; unfold Book.total pool; simpa using (hT j).2
  · rw [hpay x ε _ ho', hpay x ε _ (hfeas x ε)]; exact hJ x ε _
  · rw [← hcG]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    have h2 := integral_mem (Measure.pi fun _ : Fin (n + 1) => gumbel κ) (J x) (hJm x)
      (fun j => (c - E.δ * E.EQ j) * E.debt j) univ
    simp only [mem_univ, Set.setOf_true, Measure.restrict_univ] at h2
    simp only
    rw [h2]
    refine sum_congr rfl fun j _ => ?_
    rw [real_eq_choiceLaw (gumbel_noTies hκ) (v c x) (J x) (hJ x) j, choiceLaw_gumbel hκ n]

/-- **The paper's condition rules the single price out**: with at least two increments of debt and
bond values that fall with debt, no equilibrium of the paper has one lot at one price. -/
theorem pooled_not_source {E : Economy (Fin (n + 3)) X S} (hl : E.lam = 1) (hd : StrictMono E.debt)
    (hd0 : E.debt 0 = 0) (hQ : StrictAnti E.EQ) {κ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} {c T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ j, E.debt j ≤ T) (o : X → (Fin (n + 3) → ℝ) → Outcome (Fin (n + 3)) Unit) :
    ¬ SourceEquilibrium E (Measure.pi fun _ => gumbel κ) u (pool c T hT0) o := by
  intro H
  have hr := one_resid (E := E) hl
  have hpos : ∀ v j, 0 < choiceLaw (Measure.pi fun _ : Fin (n + 3) => gumbel κ) v j := fun v j => by
    rw [choiceLaw_gumbel hκ (n + 2)]; exact logit_pos _ _ _
  obtain ⟨p, h1, h2, -⟩ := source_to_grid (gumbel_noTies hκ) hpos H
  have hdn : ∀ j, 0 ≤ E.debt j := fun j => by rw [← hd0]; exact hd.monotone (Fin.zero_le j)
  have hiss : ∀ j, E.resid ≤ E.debt j := fun j => by rw [hr]; exact hdn j
  -- every increment sells at the one price that is quoted
  have hp : ∀ k, 0 < k → p k = c := fun k hk => by
    have hk0 : 0 < E.debt k := by rw [← hd0]; exact hd hk
    have hu : units E k = E.debt k := by unfold units; rw [hr, sub_zero, abs_of_nonneg hk0.le]
    have hinc : 0 < E.inc k := by
      unfold Economy.inc
      rw [ite_eq_left (hiss k), sub_pos, fold_max_lt]
      refine ⟨by rw [hr]; exact hk0, fun i hi => ?_⟩
      exact hd (by simpa using hi)
    have h3 := (h2 k (E.debt k) (by rw [hu, abs_of_pos hinc]; linarith) (by rw [hu])).1 (hiss k)
    refine h3.unique ⟨?_, ?_⟩
    · unfold Book.above pool; simpa using hk0
    · unfold Book.atLeast pool; simpa using hT k
  have hacc : ∀ k, E.accept k = univ.filter (k ≤ ·) := fun k => by
    ext j
    unfold Economy.accept
    simp only [ite_eq_left (hiss k), mem_filter, mem_univ, true_and]
  set π := law (Measure.pi fun _ : Fin (n + 3) => gumbel κ) o with hπ
  have hπ0 : ∀ x j, 0 < π x j := fun x j => by rw [h1.policy]; exact hpos _ _
  have hX : (univ : Finset X).Nonempty := by
    by_contra hc
    have := E.μ_sum
    rw [not_nonempty_iff_eq_empty.1 hc, sum_empty] at this
    exact zero_ne_one this
  have key : ∀ k, 0 < k → ∑ x, E.μ x * ∑ j ∈ univ.filter (k ≤ ·), π x j * (c - E.δ * E.EQ j) = 0 := fun k hk => by
    have h3 := h1.zero_profit k
    rw [hp k hk, hacc k, mul_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib] at h3
    rw [← h3]
    refine sum_congr rfl fun x _ => ?_
    have h4 : ∑ j ∈ univ.filter (k ≤ ·), π x j * (c - E.δ * E.EQ j)
        = c * ∑ j ∈ univ.filter (k ≤ ·), π x j - E.δ * ∑ j ∈ univ.filter (k ≤ ·), π x j * E.EQ j := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h4]; ring
  have hlast : (0 : Fin (n + 3)) < Fin.last (n + 2) := Fin.last_pos
  have hone : (0 : Fin (n + 3)) < 1 := Fin.zero_lt_one
  have h1l : (1 : Fin (n + 3)) < Fin.last (n + 2) := by
    rw [Fin.lt_def, Fin.val_last, Fin.val_one]; omega
  -- the last increment is worth the lowest bond value
  have hc : c = E.δ * E.EQ (Fin.last (n + 2)) := by
    have h3 := key _ hlast
    have hs : (univ.filter (Fin.last (n + 2) ≤ ·) : Finset (Fin (n + 3))) = {Fin.last (n + 2)} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => le_antisymm (Fin.le_last j) hj, fun hj => hj ▸ le_rfl⟩
    simp only [hs, sum_singleton] at h3
    rw [show ∑ x, E.μ x * (π x (Fin.last (n + 2)) * (c - E.δ * E.EQ (Fin.last (n + 2))))
      = (∑ x, E.μ x * π x (Fin.last (n + 2))) * (c - E.δ * E.EQ (Fin.last (n + 2))) by
        rw [sum_mul]; exact sum_congr rfl fun x _ => by ring] at h3
    have h4 : 0 < ∑ x, E.μ x * π x (Fin.last (n + 2)) := sum_pos (fun x _ => mul_pos (E.μ_pos x) (hπ0 x _)) hX
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4.ne')
  have h5 := key 1 hone
  refine absurd h5 (ne_of_lt (sum_neg (fun x _ => mul_neg_of_pos_of_neg (E.μ_pos x) ?_) hX))
  refine sum_neg' (fun j _ => ?_) ⟨1, by simp, ?_⟩
  · refine mul_nonpos_of_nonneg_of_nonpos (hπ0 x j).le ?_
    rw [hc, ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos E.δ_pos.le (sub_nonpos.2 (hQ.antitone (Fin.le_last j)))
  · refine mul_neg_of_pos_of_neg (hπ0 x 1) ?_
    rw [hc, ← mul_sub]
    exact mul_neg_of_pos_of_neg E.δ_pos (sub_neg.2 (hQ h1l))

end OR02
