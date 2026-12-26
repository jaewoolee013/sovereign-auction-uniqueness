import OR01Contraction

/-!
# O-R01, existence and uniqueness under logit noise and small curvature
-/

open Finset

namespace OR01

variable {ι X S : Type*} [Fintype ι] [LinearOrder ι] [Fintype X] [Fintype S]

omit [LinearOrder ι] in
lemma logit_pos [Nonempty ι] (κ : ℝ) (v : ι → ℝ) (j : ι) : 0 < logit κ v j :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

omit [LinearOrder ι] in
lemma logit_sum [Nonempty ι] (κ : ℝ) (v : ι → ℝ) : ∑ j, logit κ v j = 1 := by
  unfold logit
  rw [← sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

namespace Economy

variable (E : Economy ι X S)

include E in
lemma nonempty_X : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using E.μ_sum

/-- Unconditional weight of private state and final debt. -/
noncomputable def weight (P : ChoiceLaw ι) (u : ℝ → ℝ) (p : ι → ℝ) (z : X × ι) : ℝ :=
  E.μ z.1 * P (E.val u p z.1) z.2

/-- The bids that earn zero expected profit if the government faces the bids `p`. -/
noncomputable def bidMap (P : ChoiceLaw ι) (u : ℝ → ℝ) (p : ι → ℝ) (k : ι) : ℝ :=
  avg (univ ×ˢ E.accept k) (E.weight P u p) (fun z => E.δ * E.EQ z.2)

lemma weight_pos {P : ChoiceLaw ι} (hP : ∀ v j, 0 < P v j) (u : ℝ → ℝ) (p : ι → ℝ) (z : X × ι) :
    0 < E.weight P u p z := mul_pos (E.μ_pos _) (hP _ _)

lemma prod_nonempty (k : ι) : ((univ : Finset X) ×ˢ E.accept k).Nonempty := by
  have := E.nonempty_X
  exact univ_nonempty.product (E.accept_nonempty k)

/-- An equilibrium is exactly a fixed point of the bid map together with the policy it induces. -/
lemma isEquilibrium_iff {P : ChoiceLaw ι} (hP : ∀ v j, 0 < P v j) (u : ℝ → ℝ) (p : ι → ℝ)
    (π : X → ι → ℝ) :
    IsEquilibrium E P u p π ↔ p = E.bidMap P u p ∧ π = fun x j => P (E.val u p x) j := by
  have hden : ∀ k, 0 < ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight P u p z := fun k =>
    sum_pos (fun z _ => E.weight_pos hP u p z) (E.prod_nonempty k)
  have h1 : ∀ k, ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight P u p z
      = ∑ x, E.μ x * ∑ j ∈ E.accept k, P (E.val u p x) j := fun k => by
    rw [sum_product]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; rfl
  have h2 : ∀ k, ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight P u p z * (E.δ * E.EQ z.2)
      = E.δ * ∑ x, E.μ x * ∑ j ∈ E.accept k, P (E.val u p x) j * E.EQ j := fun k => by
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by unfold weight; ring
  constructor
  · intro h
    have hπ : π = fun x j => P (E.val u p x) j := by
      funext x j; exact h.policy x j
    refine ⟨?_, hπ⟩
    funext k
    have := h.zero_profit k
    rw [hπ] at this
    simp only at this
    unfold bidMap avg
    rw [h2, eq_div_iff (hden k).ne', h1, this]
  · rintro ⟨h, hπ⟩
    refine ⟨fun x j => by rw [hπ], fun k => ?_⟩
    have := congrFun h k
    unfold bidMap avg at this
    rw [h2, eq_div_iff (hden k).ne', h1] at this
    rw [hπ]; exact this

/-- The set of bid schedules whose entries lie between `l` and `l + D`. -/
def box (l D : ℝ) : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Icc l (l + D)

lemma bidMap_mem_box {P : ChoiceLaw ι} (hP : ∀ v j, 0 < P v j) (u : ℝ → ℝ) (p : ι → ℝ) {l D : ℝ}
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D) :
    E.bidMap P u p ∈ (box l D : Set (ι → ℝ)) := fun k _ =>
  avg_mem (E.prod_nonempty k) _ _ (fun z _ => E.weight_pos hP u p z) fun z _ => hQ z.2

variable {E}

/-- How the log weights of the choices react to a change of bids. -/
noncomputable def shift (E : Economy ι X S) (κ : ℝ) (u : ℝ → ℝ) (p p' : ι → ℝ) (z : X × ι) : ℝ :=
  κ * (E.val u p' z.1 z.2 - E.val u p z.1 z.2)
    - (Real.log (∑ i, Real.exp (κ * E.val u p' z.1 i))
      - Real.log (∑ i, Real.exp (κ * E.val u p z.1 i)))

lemma weight_shift [Nonempty ι] (κ : ℝ) (u : ℝ → ℝ) (p p' : ι → ℝ) (z : X × ι) :
    E.weight (logit κ) u p' z
      = E.weight (logit κ) u p z * Real.exp (E.shift κ u p p' z) := by
  have h : ∀ q : ι → ℝ, 0 < ∑ i, Real.exp (κ * E.val u q z.1 i) := fun q =>
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  unfold weight logit shift
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (h p'), Real.exp_log (h p), mul_sub, Real.exp_sub]
  have := (h p).ne'; have := (h p').ne'; have := (Real.exp_pos (κ * E.val u p z.1 z.2)).ne'
  field_simp

/-- Bids react to the distance between two bid schedules with a triangular part (beyond `k`) and a
curvature part `ω` (all increments). -/
lemma bidMap_lip [Nonempty ι] {κ m ω D : ℝ} {u : ℝ → ℝ} {p p' : ι → ℝ}
    (hQ : ∀ i j, E.δ * E.EQ i - E.δ * E.EQ j ≤ D) (k : ι)
    (hs : ∀ x x' j j', j ∈ E.accept k → j' ∈ E.accept k →
      E.shift κ u p p' (x, j) - E.shift κ u p p' (x', j')
        ≤ κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
          + ω * ∑ i, |E.inc i| * |p' i - p i|) :
    |E.bidMap (logit κ) u p' k - E.bidMap (logit κ) u p k|
      ≤ D * (κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
          + ω * ∑ i, |E.inc i| * |p' i - p i|) / 4 := by
  have := avg_lip (E.prod_nonempty k) (E.weight (logit κ) u p) (fun z => E.δ * E.EQ z.2)
    (E.shift κ u p p') (fun z _ => E.weight_pos (logit_pos κ) u p z)
    (fun z _ z' _ => hQ z.2 z'.2)
    (fun z hz z' hz' => hs z.1 z'.1 z.2 z'.2 (mem_product.1 hz).2 (mem_product.1 hz').2)
  have h : E.bidMap (logit κ) u p' k = avg (univ ×ˢ E.accept k)
      (fun i => E.weight (logit κ) u p i * Real.exp (E.shift κ u p p' i))
      (fun z => E.δ * E.EQ z.2) := by
    unfold bidMap
    congr 1
    funext z
    exact E.weight_shift κ u p p' z
  rw [h]
  exact this

/-- The nonlinear part of the utility function. -/
def bend (u : ℝ → ℝ) (m : ℝ) (c : ℝ) : ℝ := u c - m * c

/-- Curvature bound: on `C` the utility function is linear with slope `m` up to a function with
Lipschitz constant `η`. -/
def NearLinear (u : ℝ → ℝ) (m η : ℝ) (C : Set ℝ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, |bend u m c - bend u m c'| ≤ η * |c - c'|

lemma val_eq (u : ℝ → ℝ) (m : ℝ) (p : ι → ℝ) (x : X) (j : ι) :
    E.val u p x j = m * (E.y - E.g x - E.b0) + m * E.revenue p j + bend u m (E.cons p x j)
      + E.β * E.EV j := by
  unfold val bend cons; ring

section estimate

variable {κ m η Γ : ℝ} {u : ℝ → ℝ} {C : Set ℝ} {p p' : ι → ℝ}

lemma bend_diff (hu : NearLinear u m η C) (hη : 0 ≤ η)
    (hC : ∀ x j, E.cons p x j ∈ C) (hC' : ∀ x j, E.cons p' x j ∈ C) (x : X) (j : ι) :
    |bend u m (E.cons p' x j) - bend u m (E.cons p x j)|
      ≤ η * ∑ i, |E.inc i| * |p' i - p i| := by
  refine (hu _ (hC' x j) _ (hC x j)).trans (mul_le_mul_of_nonneg_left ?_ hη)
  have : E.cons p' x j - E.cons p x j = E.revenue p' j - E.revenue p j := by
    unfold cons; ring
  rw [this]
  exact E.abs_revenue_sub_le p p' j

/-- The change of the log denominator differs across private states only through curvature. -/
lemma logZ_diff [Nonempty ι] (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hη : 0 ≤ η) (hu : NearLinear u m η C)
    (hC : ∀ x j, E.cons p x j ∈ C) (hC' : ∀ x j, E.cons p' x j ∈ C)
    (hΓ : ∀ x x', |E.g x - E.g x'| ≤ Γ) (x x' : X) :
    |(Real.log (∑ i, Real.exp (κ * E.val u p' x i)) - Real.log (∑ i, Real.exp (κ * E.val u p x i)))
      - (Real.log (∑ i, Real.exp (κ * E.val u p' x' i))
        - Real.log (∑ i, Real.exp (κ * E.val u p x' i)))|
      ≤ κ * η * (2 + κ * m * Γ / 2) * ∑ i, |E.inc i| * |p' i - p i| := by
  set T := ∑ i, |E.inc i| * |p' i - p i| with hT
  set θ : ι → ℝ := fun j => κ * (m * (E.revenue p' j - E.revenue p j)) with hθ
  -- step 1: replace the change of values by its linear part
  have step1 : ∀ x, |Real.log (∑ i, Real.exp (κ * E.val u p' x i))
      - Real.log (∑ i, Real.exp (κ * E.val u p x i) * Real.exp (θ i))| ≤ κ * (η * T) := by
    intro x
    have := log_sum_lip (s := univ) univ_nonempty
      (fun i => Real.exp (κ * E.val u p x i) * Real.exp (θ i))
      (fun i => κ * (bend u m (E.cons p' x i) - bend u m (E.cons p x i)))
      (fun i _ => by positivity) (R := κ * (η * T)) (fun i _ => by
        rw [abs_mul, abs_of_nonneg hκ]
        exact mul_le_mul_of_nonneg_left (bend_diff hu hη hC hC' x i) hκ)
    convert this using 4
    refine sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add, ← Real.exp_add, val_eq u m p' x i, val_eq u m p x i]
    congr 1
    simp only [hθ]; ring
  -- step 2: interaction between the linear change and the level of spending
  have hr : ∀ i ∈ (univ : Finset ι), ∀ j ∈ (univ : Finset ι),
      κ * (bend u m (E.cons p x i) - bend u m (E.cons p x' i))
        - κ * (bend u m (E.cons p x j) - bend u m (E.cons p x' j)) ≤ κ * (2 * (η * Γ)) := by
    intro i _ j _
    have h : ∀ i, |bend u m (E.cons p x i) - bend u m (E.cons p x' i)| ≤ η * Γ := fun i => by
      refine (hu _ (hC x i) _ (hC x' i)).trans (mul_le_mul_of_nonneg_left ?_ hη)
      have : E.cons p x i - E.cons p x' i = E.g x' - E.g x := by unfold cons; ring
      rw [this]; exact hΓ x' x
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    linarith [(abs_le.1 (h i)).2, (abs_le.1 (h j)).1]
  have hθr : ∀ i ∈ (univ : Finset ι), ∀ j ∈ (univ : Finset ι), θ i - θ j ≤ κ * (m * T) := by
    intro i _ j _
    simp only [hθ]
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (E.revenue_diff_le p p' i j) hm) hκ
  have step2 := interaction_bound (s := univ) univ_nonempty (fun i => Real.exp (κ * E.val u p x' i))
    (fun i => κ * (bend u m (E.cons p x i) - bend u m (E.cons p x' i))) θ
    (fun i _ => Real.exp_pos _) hr hθr
  -- the two states differ by a constant plus the curvature term
  set K := κ * (m * (E.g x' - E.g x)) with hK
  have hval : ∀ i, Real.exp (κ * E.val u p x i) = Real.exp K * (Real.exp (κ * E.val u p x' i)
      * Real.exp (κ * (bend u m (E.cons p x i) - bend u m (E.cons p x' i)))) := by
    intro i
    rw [← Real.exp_add, ← Real.exp_add, val_eq u m p x i, val_eq u m p x' i]
    congr 1
    simp only [hK]; ring
  have hlog1 : Real.log (∑ i, Real.exp (κ * E.val u p x i)) = K
      + Real.log (∑ i, Real.exp (κ * E.val u p x' i)
        * Real.exp (κ * (bend u m (E.cons p x i) - bend u m (E.cons p x' i)))) := by
    rw [sum_congr rfl fun i _ => hval i, ← mul_sum, Real.log_mul (Real.exp_pos _).ne', Real.log_exp]
    exact (sum_pos (fun _ _ => by positivity) univ_nonempty).ne'
  have hlog2 : Real.log (∑ i, Real.exp (κ * E.val u p x i) * Real.exp (θ i)) = K
      + Real.log (∑ i, Real.exp (κ * E.val u p x' i)
        * Real.exp (κ * (bend u m (E.cons p x i) - bend u m (E.cons p x' i)))
        * Real.exp (θ i)) := by
    have : ∀ i ∈ (univ : Finset ι), Real.exp (κ * E.val u p x i) * Real.exp (θ i)
        = Real.exp K * (Real.exp (κ * E.val u p x' i)
          * Real.exp (κ * (bend u m (E.cons p x i) - bend u m (E.cons p x' i)))
          * Real.exp (θ i)) := fun i _ => by rw [hval i]; ring
    rw [sum_congr rfl this, ← mul_sum, Real.log_mul (Real.exp_pos _).ne', Real.log_exp]
    exact (sum_pos (fun _ _ => by positivity) univ_nonempty).ne'
  have a1 := abs_le.1 (step1 x)
  have a2 := abs_le.1 (step1 x')
  have a3 := abs_le.1 step2
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- Bound on the reaction of log weights, any distribution of spending. -/
lemma shift_osc [Nonempty ι] (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hη : 0 ≤ η) (hu : NearLinear u m η C)
    (hC : ∀ x j, E.cons p x j ∈ C) (hC' : ∀ x j, E.cons p' x j ∈ C)
    (hΓ : ∀ x x', |E.g x - E.g x'| ≤ Γ) (k : ι) (x x' : X) (j j' : ι)
    (hj : j ∈ E.accept k) (hj' : j' ∈ E.accept k) :
    E.shift κ u p p' (x, j) - E.shift κ u p p' (x', j')
      ≤ κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
        + κ * η * (4 + κ * m * Γ / 2) * ∑ i, |E.inc i| * |p' i - p i| := by
  have h1 := abs_le.1 (logZ_diff (E := E) hκ hm hη hu hC hC' hΓ x x')
  have h2 := (abs_le.1 (bend_diff hu hη hC hC' x j)).2
  have h3 := (abs_le.1 (bend_diff hu hη hC hC' x' j')).1
  have h4 := mul_le_mul_of_nonneg_left (E.revenue_diff_le_beyond p p' hj hj')
    (mul_nonneg hκ hm)
  have h5 := mul_le_mul_of_nonneg_left h2 hκ
  have h6 := mul_le_mul_of_nonneg_left h3 hκ
  unfold shift
  simp only
  rw [val_eq u m p' x j, val_eq u m p x j, val_eq u m p' x' j', val_eq u m p x' j']
  nlinarith [h1.1, h1.2]

/-- The same bound when public spending is known: the constant is smaller. -/
lemma shift_osc_known (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hη : 0 ≤ η) (hu : NearLinear u m η C)
    (hC : ∀ x j, E.cons p x j ∈ C) (hC' : ∀ x j, E.cons p' x j ∈ C)
    (hg : ∀ x x', E.g x = E.g x') (k : ι) (x x' : X) (j j' : ι)
    (hj : j ∈ E.accept k) (hj' : j' ∈ E.accept k) :
    E.shift κ u p p' (x, j) - E.shift κ u p p' (x', j')
      ≤ κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
        + 2 * κ * η * ∑ i, |E.inc i| * |p' i - p i| := by
  have hc : ∀ q i, E.val u q x' i = E.val u q x i := fun q i => by
    unfold val cons; rw [hg x' x]
  have h2 := (abs_le.1 (bend_diff hu hη hC hC' x j)).2
  have h3 := (abs_le.1 (bend_diff hu hη hC hC' x j')).1
  have h4 := mul_le_mul_of_nonneg_left (E.revenue_diff_le_beyond p p' hj hj')
    (mul_nonneg hκ hm)
  have h5 := mul_le_mul_of_nonneg_left h2 hκ
  have h6 := mul_le_mul_of_nonneg_left h3 hκ
  unfold shift
  simp only [hc]
  rw [val_eq u m p' x j, val_eq u m p x j, val_eq u m p' x j', val_eq u m p x j']
  nlinarith

end estimate

/-- The bid for an increment that is executed at one debt level only does not react. -/
lemma bidMap_outer [Nonempty ι] {κ : ℝ} {u : ℝ → ℝ} (p : ι → ℝ) {k : ι} (hk : k ∉ E.inner) :
    E.bidMap (logit κ) u p k = E.δ * E.EQ k := by
  have h1 : ∀ z ∈ (univ : Finset X) ×ˢ E.accept k, E.δ * E.EQ z.2 = E.δ * E.EQ k := by
    intro z hz
    rw [E.accept_of_not_inner hk, mem_product, mem_singleton] at hz
    rw [hz.2]
  have h2 : 0 < ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight (logit κ) u p z :=
    sum_pos (fun z _ => E.weight_pos (logit_pos κ) u p z) (E.prod_nonempty k)
  unfold bidMap avg
  have h3 : ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight (logit κ) u p z * (E.δ * E.EQ z.2)
      = (E.δ * E.EQ k) * ∑ z ∈ (univ : Finset X) ×ˢ E.accept k, E.weight (logit κ) u p z := by
    rw [mul_sum]
    exact sum_congr rfl fun z hz => by rw [h1 z hz, mul_comm]
  rw [h3, mul_div_assoc, div_self h2.ne', mul_one]

/-- One round of best responses strictly shrinks the distance between two bid schedules in the
weighted norm, unless they raise the same revenue at every choice. -/
lemma strict_decrease [Nonempty ι] {κ m ω D : ℝ} {u : ℝ → ℝ} {p p' : ι → ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hQ : ∀ i j, E.δ * E.EQ i - E.δ * E.EQ j ≤ D)
    (hs : ∀ k x x' j j', j ∈ E.accept k → j' ∈ E.accept k →
      E.shift κ u p p' (x, j) - E.shift κ u p p' (x', j')
        ≤ κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
          + ω * ∑ i, |E.inc i| * |p' i - p i|) :
    ∑ k, E.wt (κ * m * D / 4) k
        * (|E.inc k| * |E.bidMap (logit κ) u p' k - E.bidMap (logit κ) u p k|)
      + (1 - ω * D / 4 * E.mass (κ * m * D / 4))
        * ∑ i, |E.inc i| * |p' i - p i|
      ≤ ∑ k, E.wt (κ * m * D / 4) k * (|E.inc k| * |p' k - p k|) := by
  refine E.weighted_decrease (by positivity) _ _ (fun k => by positivity) (fun k hk => by
    rw [bidMap_outer _ hk, bidMap_outer _ hk, sub_self, abs_zero, mul_zero]) ?_
  intro k
  refine mul_le_mul_of_nonneg_left ((E.bidMap_lip hQ k (hs k)).trans (le_of_eq ?_)) (abs_nonneg _)
  ring

/-- Bid schedules at zero weighted distance raise the same revenue, hence induce the same bids. -/
lemma bidMap_congr {P : ChoiceLaw ι} {u : ℝ → ℝ} {p p' : ι → ℝ}
    (h : ∑ i, |E.inc i| * |p' i - p i| = 0) : E.bidMap P u p' = E.bidMap P u p := by
  have hr : E.revenue p' = E.revenue p := by
    funext j
    have := E.abs_revenue_sub_le p p' j
    rw [h] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hv : E.val u p' = E.val u p := by
    funext x j; unfold val cons; rw [hr]
  funext k
  unfold bidMap
  congr 1
  funext z; unfold weight; rw [hv]

lemma continuous_revenue (j : ι) : Continuous fun p : ι → ℝ => E.revenue p j := by
  unfold revenue
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const

lemma continuousOn_bidMap [Nonempty ι] {κ : ℝ} {u : ℝ → ℝ} {C : Set ℝ} {K : Set (ι → ℝ)}
    (hu : ContinuousOn u C) (hC : ∀ p ∈ K, ∀ x j, E.cons p x j ∈ C) (k : ι) :
    ContinuousOn (fun p => E.bidMap (logit κ) u p k) K := by
  have hv : ∀ x j, ContinuousOn (fun p => E.val u p x j) K := fun x j => by
    unfold val
    refine ContinuousOn.add ?_ continuousOn_const
    refine hu.comp ?_ fun p hp => hC p hp x j
    unfold cons
    exact (continuous_const.add (E.continuous_revenue j)).continuousOn
  have hw : ∀ z, ContinuousOn (fun p => E.weight (logit κ) u p z) K := fun z => by
    unfold weight logit
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hv _ _))
    · exact continuousOn_finsetSum _ fun i _ =>
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hv _ _))
    · exact fun p _ => (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
  unfold bidMap avg
  refine ContinuousOn.div ?_ ?_ ?_
  · exact continuousOn_finsetSum _ fun z _ => (hw z).mul continuousOn_const
  · exact continuousOn_finsetSum _ fun z _ => hw z
  · exact fun p _ => (sum_pos (fun z _ => E.weight_pos (logit_pos κ) u p z)
      (E.prod_nonempty k)).ne'

lemma NearLinear.continuousOn {u : ℝ → ℝ} {m η : ℝ} {C : Set ℝ} (hη : 0 ≤ η)
    (h : NearLinear u m η C) : ContinuousOn u C := by
  have h1 : ContinuousOn (bend u m) C := by
    have : LipschitzOnWith ⟨η, hη⟩ (bend u m) C :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]; exact h x hx y hy
    exact this.continuousOn
  have h2 : ContinuousOn (fun c : ℝ => m * c) C := (continuous_const.mul continuous_id).continuousOn
  refine (h1.add h2).congr fun c _ => ?_
  simp [bend]

/-- Existence and uniqueness from a bound on the reaction of log weights. -/
theorem existsUnique_of_shift [Nonempty ι] {κ m ω l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hu : ContinuousOn u C)
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hs : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ p' ∈ (box l D : Set (ι → ℝ)),
      ∀ k x x' j j', j ∈ E.accept k → j' ∈ E.accept k →
      E.shift κ u p p' (x, j) - E.shift κ u p p' (x', j')
        ≤ κ * m * E.beyondSum (fun i => |E.inc i| * |p' i - p i|) k
          + ω * ∑ i, |E.inc i| * |p' i - p i|)
    (hsmall : ω * D / 4 * E.mass (κ * m * D / 4) < 1) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  obtain ⟨j0⟩ := (inferInstance : Nonempty ι)
  have : Nonempty ι := ⟨j0⟩
  have hD : 0 ≤ D := by linarith [(hQ j0).1, (hQ j0).2]
  have hQ' : ∀ i j, E.δ * E.EQ i - E.δ * E.EQ j ≤ D := fun i j => by
    linarith [(hQ i).2, (hQ j).1]
  have hbox : ∀ p, E.bidMap (logit κ) u p ∈ (box l D : Set (ι → ℝ)) := fun p =>
    E.bidMap_mem_box (logit_pos κ) u p hQ
  have hwt : ∀ k, 0 ≤ E.wt (κ * m * D / 4) k := fun k =>
    zero_le_one.trans (E.one_le_wt (by positivity) k)
  have hdec := fun p hp p' hp' => strict_decrease (E := E) hκ hm hD hQ' (hs p hp p' hp')
  -- existence
  have hcomp : IsCompact (box l D : Set (ι → ℝ)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (box l D : Set (ι → ℝ)).Nonempty := ⟨_, hbox 0⟩
  have hcont : ContinuousOn (fun p : ι → ℝ => ∑ k, E.wt (κ * m * D / 4) k
      * (|E.inc k| * |E.bidMap (logit κ) u p k - p k|)) (box l D) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_bidMap hu hC k).sub (continuous_apply k).continuousOn).abs)
  obtain ⟨p0, hp0, hmin⟩ := hcomp.exists_isMinOn hne hcont
  set p1 := E.bidMap (logit κ) u p0 with hp1
  have hE : ∑ i, |E.inc i| * |p1 i - p0 i| = 0 := by
    have h1 := hdec p0 hp0 p1 (hbox p0)
    have h2 := hmin (hbox p0)
    simp only [Set.mem_ofPred_eq] at h2
    rw [← hp1] at h1 h2
    have h3 : 0 ≤ ∑ i, |E.inc i| * |p1 i - p0 i| := sum_nonneg fun i _ => by positivity
    nlinarith
  have hfix : p1 = E.bidMap (logit κ) u p1 := by
    rw [bidMap_congr hE]
  refine ⟨(p1, fun x j => logit κ (E.val u p1 x) j),
    (E.isEquilibrium_iff (logit_pos κ) u _ _).2 ⟨hfix, rfl⟩, ?_⟩
  -- uniqueness
  rintro ⟨q, π⟩ hq
  obtain ⟨hq1, hq2⟩ := (E.isEquilibrium_iff (logit_pos κ) u _ _).1 hq
  simp only at hq1 hq2
  have hqb : q ∈ (box l D : Set (ι → ℝ)) := by rw [hq1]; exact hbox q
  have h1 := hdec p1 (hbox p0) q hqb
  rw [← hq1, ← hfix] at h1
  have h3 : 0 ≤ ∑ i, |E.inc i| * |q i - p1 i| := sum_nonneg fun i _ => by positivity
  have hE' : ∑ i, |E.inc i| * |q i - p1 i| = 0 := by nlinarith
  have hqp : q = p1 := by rw [hq1, bidMap_congr hE', ← hfix]
  rw [Prod.mk.injEq]
  exact ⟨hqp, by rw [hq2, hqp]⟩

/-- **Theorem A, explicit form.** Logit noise with inverse scale `κ`, utility within `η` of slope
`m` on the consumption set `C`, spending with range at most `Γ`. If
`(κ η D size / 4) (4 + κ m Γ / 2) exp (κ m D size / 4) < 1`
there is exactly one equilibrium. The bound does not involve the number of grid points, the
continuation values of the government, or income. -/
theorem existsUnique_explicit [Nonempty ι] {κ m η Γ l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hη : 0 ≤ η) (hu : NearLinear u m η C)
    (hΓ : ∀ x x', |E.g x - E.g x'| ≤ Γ)
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : κ * η * (4 + κ * m * Γ / 2) * D / 4
      * (E.size * Real.exp (κ * m * D / 4 * E.size)) < 1) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  obtain ⟨x0⟩ := E.nonempty_X
  have hΓ0 : 0 ≤ Γ := (abs_nonneg _).trans (hΓ x0 x0)
  have hD : 0 ≤ D := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι); linarith [(hQ j).1, (hQ j).2]
  exact existsUnique_of_shift hκ hm (hu.continuousOn hη) hQ hC
    (fun p hp p' hp' k x x' j j' hj hj' =>
      shift_osc hκ hm hη hu (hC p hp) (hC p' hp') hΓ k x x' j j' hj hj')
    ((mul_le_mul_of_nonneg_left (E.mass_le (by positivity)) (by positivity)).trans_lt hsmall)

/-- **Theorem A for known spending**, with a smaller constant:
`(κ (2η) D size / 4) exp (κ m D size / 4) < 1`. -/
theorem existsUnique_explicit_known [Nonempty ι] {κ m η l D : ℝ} {u : ℝ → ℝ} {C : Set ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hη : 0 ≤ η) (hu : NearLinear u m η C)
    (hg : ∀ x x', E.g x = E.g x')
    (hQ : ∀ j, l ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ l + D)
    (hC : ∀ p ∈ (box l D : Set (ι → ℝ)), ∀ x j, E.cons p x j ∈ C)
    (hsmall : 2 * κ * η * D / 4 * (E.size * Real.exp (κ * m * D / 4 * E.size)) < 1) :
    ∃! e : (ι → ℝ) × (X → ι → ℝ), IsEquilibrium E (logit κ) u e.1 e.2 := by
  have hD : 0 ≤ D := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι); linarith [(hQ j).1, (hQ j).2]
  exact existsUnique_of_shift hκ hm (hu.continuousOn hη) hQ hC
    (fun p hp p' hp' k x x' j j' hj hj' =>
      shift_osc_known hκ hm hη hu (hC p hp) (hC p' hp') hg k x x' j j' hj hj')
    ((mul_le_mul_of_nonneg_left (E.mass_le (by positivity)) (by positivity)).trans_lt hsmall)

end Economy

end OR01
