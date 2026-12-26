import OR01Two

/-!
# O-R01, four debt levels: the curvature threshold is not a constant

For two debt levels `κ · (u'(c₀) - u'(c₁)) · D · n₀ ≤ 4` is enough for uniqueness, whatever the size
of `κ m D n₀`. With four debt levels no constant works: here is a family of logit economies with
logarithmic utility, debt levels `1, 2, 3, 4`, prices in `[1/2, 1]`, for which the curvature index
tends to zero and there are still three equilibria.
-/

open Finset

namespace OR01

namespace Four

/-- Income `Y`, one period debt with debt service `due`, continuation values `w`. -/
noncomputable def eco (β δ due Y : ℝ) (hδ : 0 < δ) (w : Fin 4 → ℝ) : Economy (Fin 4) Unit Unit where
  debt := ![1, 2, 3, 4]
  debt_mono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp <;> norm_num
  b0 := due
  lam := 1
  y := Y + due
  g := fun _ => 0
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_sum := by simp
  β := β
  δ := δ
  δ_pos := hδ
  prS := fun _ => 1
  prS_nonneg := fun _ => zero_le_one
  prS_sum := by simp
  V := fun _ j => w j / β
  Q := fun _ => ![1 / δ, 1 / δ, 1 / δ, 1 / 2 / δ]

section
variable {β δ due Y : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (w : Fin 4 → ℝ)

lemma resid : (eco β δ due Y hδ w).resid = 0 := by simp [Economy.resid, eco]

include hβ in
lemma βEV (j : Fin 4) : (eco β δ due Y hδ w).β * (eco β δ due Y hδ w).EV j = w j := by
  simp [Economy.EV, eco]; field_simp

lemma δEQ (j : Fin 4) : (eco β δ due Y hδ w).δ * (eco β δ due Y hδ w).EQ j = ![1, 1, 1, 1 / 2] j := by
  fin_cases j <;> simp [Economy.EQ, eco] <;> field_simp

lemma issue (j : Fin 4) : (eco β δ due Y hδ w).resid ≤ (eco β δ due Y hδ w).debt j := by
  rw [resid]; fin_cases j <;> simp [eco]

lemma accept0 : (eco β δ due Y hδ w).accept 0 = {0, 1, 2, 3} := by
  unfold Economy.accept; rw [ite_eq_left (issue hδ w 0)]; decide

lemma accept1 : (eco β δ due Y hδ w).accept 1 = {1, 2, 3} := by
  unfold Economy.accept; rw [ite_eq_left (issue hδ w 1)]; decide

lemma accept2 : (eco β δ due Y hδ w).accept 2 = {2, 3} := by
  unfold Economy.accept; rw [ite_eq_left (issue hδ w 2)]; decide

lemma accept3 : (eco β δ due Y hδ w).accept 3 = {3} := by
  unfold Economy.accept; rw [ite_eq_left (issue hδ w 3)]; decide

lemma inc (k : Fin 4) : (eco β δ due Y hδ w).inc k = 1 := by
  unfold Economy.inc
  rw [ite_eq_left (issue hδ w k), resid]
  fin_cases k
  · rw [show univ.filter (fun j : Fin 4 => j < _) = ∅ by decide, fold_empty]; simp [eco]
  · rw [show univ.filter (fun j : Fin 4 => j < _) = {0} by decide, fold_singleton]
    simp [eco]; norm_num
  · rw [show univ.filter (fun j : Fin 4 => j < _) = {0, 1} by decide,
      fold_insert (by decide), fold_singleton]
    simp [eco]; norm_num
  · rw [show univ.filter (fun j : Fin 4 => j < _) = {0, 1, 2} by decide,
      fold_insert (by decide), fold_insert (by decide), fold_singleton]
    simp [eco]; norm_num

lemma size : (eco β δ due Y hδ w).size = 4 := by
  unfold Economy.size; simp [inc]

lemma cons_eq (p : Fin 4 → ℝ) (x : Unit) (j : Fin 4) :
    (eco β δ due Y hδ w).cons p x j =
      Y + ![p 0, p 0 + p 1, p 0 + p 1 + p 2, p 0 + p 1 + p 2 + p 3] j := by
  have : (eco β δ due Y hδ w).y - (eco β δ due Y hδ w).g x - (eco β δ due Y hδ w).b0 = Y := by
    simp [eco]
  unfold Economy.cons Economy.revenue
  rw [this, sum_filter, Fin.sum_univ_four, accept0, accept1, accept2, accept3]
  simp only [inc, mul_one]
  fin_cases j <;> simp

end

/-! ### The scalar equation

`z` is consumption at the highest debt level; `E j` are normalised continuation values. -/

/-- unnormalised logit weight -/
noncomputable def wt (K e c : ℝ) : ℝ := Real.exp (K * (Real.log c + e))

lemma wt_pos (K e c : ℝ) : 0 < wt K e c := Real.exp_pos _

/-- mean price when the weight on full repayment is `A` and the weight on half repayment `B` -/
noncomputable def price (A B : ℝ) : ℝ := (A + B / 2) / (A + B)

lemma price_gt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : 1 / 2 < price A B := by
  unfold price; rw [lt_div_iff₀ (by positivity)]; linarith

lemma price_lt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : price A B < 1 := by
  unfold price; rw [div_lt_one (by positivity)]; linarith

variable (K : ℝ) (e : Fin 4 → ℝ)

noncomputable def c3 (z : ℝ) : ℝ := z - 1 / 2
noncomputable def w4 (z : ℝ) : ℝ := wt K (e 3) z
noncomputable def w3 (z : ℝ) : ℝ := wt K (e 2) (c3 z)
noncomputable def c2 (z : ℝ) : ℝ := c3 z - price (w3 K e z) (w4 K e z)
noncomputable def w2 (z : ℝ) : ℝ := wt K (e 1) (c2 K e z)
noncomputable def c1 (z : ℝ) : ℝ := c2 K e z - price (w2 K e z + w3 K e z) (w4 K e z)
noncomputable def w1 (z : ℝ) : ℝ := wt K (e 0) (c1 K e z)
noncomputable def c0 (z : ℝ) : ℝ :=
  c1 K e z - price (w1 K e z + w2 K e z + w3 K e z) (w4 K e z)

variable {K e}

lemma equilibrium_of_root {β δ due Y z : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (h : c0 K e z = Y) :
    ∃ q : (Fin 4 → ℝ) × (Unit → Fin 4 → ℝ),
      IsEquilibrium (eco β δ due Y hδ e) (logit K) Real.log q.1 q.2 ∧
        Y + (q.1 0 + q.1 1 + q.1 2 + q.1 3) = z := by
  set a := w1 K e z with ha
  set b := w2 K e z with hb
  set c := w3 K e z with hc
  set d := w4 K e z with hd
  have pa : 0 < a := wt_pos _ _ _
  have pb : 0 < b := wt_pos _ _ _
  have pc : 0 < c := wt_pos _ _ _
  have pd : 0 < d := wt_pos _ _ _
  set p : Fin 4 → ℝ := ![price (a + b + c) d, price (b + c) d, price c d, 1 / 2] with hp
  have e0 : Y + p 0 = c1 K e z := by rw [← h]; simp only [c0, hp]; simp; ring
  have e1 : Y + (p 0 + p 1) = c2 K e z := by
    rw [← add_assoc, e0]; simp only [c1, hp]; simp; ring
  have e2 : Y + (p 0 + p 1 + p 2) = c3 z := by
    rw [← add_assoc, e1]; simp only [c2, hp]; simp; ring
  have e3 : Y + (p 0 + p 1 + p 2 + p 3) = z := by
    rw [← add_assoc, e2]; simp only [c3, hp]; simp
  have hexp : ∀ x j, Real.exp (K * (eco β δ due Y hδ e).val Real.log p x j) = ![a, b, c, d] j := by
    intro x j
    unfold Economy.val
    rw [βEV hβ, cons_eq]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, e0]; rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, e1]; rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val, e2]; rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val, e3]; rfl
  refine ⟨(p, fun x => logit K ((eco β δ due Y hδ e).val Real.log p x)),
    ⟨fun _ _ => rfl, fun k => ?_⟩, e3⟩
  have hμ : ∀ x, (eco β δ due Y hδ e).μ x = 1 := fun _ => rfl
  simp only [univ_unique, sum_singleton, hμ, one_mul]
  have hδQ : ∀ s : Finset (Fin 4), ∀ f : Fin 4 → ℝ,
      (eco β δ due Y hδ e).δ * ∑ j ∈ s, f j * (eco β δ due Y hδ e).EQ j =
        ∑ j ∈ s, f j * (![1, 1, 1, 1 / 2] : Fin 4 → ℝ) j := fun s f => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_left_comm, δEQ]
  rw [hδQ]
  unfold logit
  simp only [hexp, Fin.sum_univ_four]
  have hZ : 0 < a + b + c + d := by positivity
  fin_cases k
  · simp only [Fin.zero_eta, accept0]
    simp [hp, price]
    field_simp
    ring
  · simp only [Fin.mk_one, accept1]
    simp [hp, price]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, accept2]
    simp [hp, price]
    field_simp
  · simp only [Fin.reduceFinMk, accept3]
    simp [hp, mul_comm]

/-! ### Derivative of the scalar equation -/

lemma wt_deriv {c : ℝ → ℝ} {c' ε z : ℝ} (hc : HasDerivAt c c' z) (h : c z ≠ 0) :
    HasDerivAt (fun t => wt K ε (c t)) (wt K ε (c z) * (K * (c' / c z))) z :=
  (((hc.log h).add_const ε).const_mul K).exp

lemma price_deriv {A B : ℝ → ℝ} {A' B' z : ℝ} (hA : HasDerivAt A A' z) (hB : HasDerivAt B B' z)
    (h : A z + B z ≠ 0) :
    HasDerivAt (fun t => price (A t) (B t)) ((A' * B z - A z * B') / (2 * (A z + B z) ^ 2)) z := by
  refine ((hA.add (hB.div_const 2)).div (hA.add hB) h).congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  ring

/-- one step of the backward recursion: derivative of the mean price -/
noncomputable def dprice (A B A' B' : ℝ) : ℝ := (A' * B - A * B') / (2 * (A + B) ^ 2)

/-- slope of the scalar equation, from weights and consumption levels -/
noncomputable def slopeAt (K a b c d x1 x2 x3 x4 : ℝ) : ℝ :=
  let s4 := d * (K * (1 / x4))
  let s3 := c * (K * (1 / x3))
  let d2 := 1 - dprice c d s3 s4
  let s2 := b * (K * (d2 / x2))
  let d1 := d2 - dprice (b + c) d (s2 + s3) s4
  let s1 := a * (K * (d1 / x1))
  d1 - dprice (a + b + c) d (s1 + s2 + s3) s4

lemma c2_mem (z : ℝ) : z - 3 / 2 < c2 K e z ∧ c2 K e z < z - 1 := by
  have h := price_gt (wt_pos K (e 2) (c3 z)) (wt_pos K (e 3) z)
  have h' := price_lt (wt_pos K (e 2) (c3 z)) (wt_pos K (e 3) z)
  unfold c2 w3 w4 c3 at *
  constructor <;> linarith

lemma c1_mem (z : ℝ) : z - 5 / 2 < c1 K e z ∧ c1 K e z < z - 3 / 2 := by
  have hA : 0 < w2 K e z + w3 K e z := add_pos (wt_pos _ _ _) (wt_pos _ _ _)
  have h := price_gt hA (wt_pos K (e 3) z)
  have h' := price_lt hA (wt_pos K (e 3) z)
  have := c2_mem (K := K) (e := e) z
  unfold c1 w4
  constructor <;> linarith [this.1, this.2]

lemma c0_mem (z : ℝ) : z - 7 / 2 < c0 K e z ∧ c0 K e z < z - 2 := by
  have hA : 0 < w1 K e z + w2 K e z + w3 K e z :=
    add_pos (add_pos (wt_pos _ _ _) (wt_pos _ _ _)) (wt_pos _ _ _)
  have h := price_gt hA (wt_pos K (e 3) z)
  have h' := price_lt hA (wt_pos K (e 3) z)
  have := c1_mem (K := K) (e := e) z
  unfold c0 w4
  constructor <;> linarith [this.1, this.2]

lemma hasDerivAt_c0 {z : ℝ} (hz : 5 / 2 < z) :
    HasDerivAt (c0 K e) (slopeAt K (w1 K e z) (w2 K e z) (w3 K e z) (w4 K e z)
      (c1 K e z) (c2 K e z) (c3 z) z) z := by
  have h4 : HasDerivAt (w4 K e) (w4 K e z * (K * (1 / z))) z :=
    wt_deriv (c := fun t => t) (hasDerivAt_id' z) (by linarith)
  have h3 : HasDerivAt c3 1 z := (hasDerivAt_id' z).sub_const _
  have k3 : HasDerivAt (w3 K e) (w3 K e z * (K * (1 / c3 z))) z :=
    wt_deriv h3 (by unfold c3; linarith)
  have p3 := wt_pos K (e 2) (c3 z)
  have p4 := wt_pos K (e 3) z
  have h2 : HasDerivAt (c2 K e) _ z := h3.sub (price_deriv k3 h4 (add_pos p3 p4).ne')
  have m2 := c2_mem (K := K) (e := e) z
  have k2 : HasDerivAt (w2 K e) _ z := wt_deriv h2 (by linarith [m2.1])
  have p2 := wt_pos K (e 1) (c2 K e z)
  have h1 : HasDerivAt (c1 K e) _ z :=
    h2.sub (price_deriv (k2.add k3) h4 (add_pos (add_pos p2 p3) p4).ne')
  have m1 := c1_mem (K := K) (e := e) z
  have k1 : HasDerivAt (w1 K e) _ z := wt_deriv h1 (by linarith [m1.1])
  have p1 := wt_pos K (e 0) (c1 K e z)
  exact h1.sub (price_deriv ((k1.add k2).add k3) h4
    (add_pos (add_pos (add_pos p1 p2) p3) p4).ne')

/-! ### The design point -/

/-- With income `Y = G³ / 12000` and inverse noise `κ = G Y`, and choice probabilities
`1/2, 1/6, 1/12, 1/4`, the scalar equation slopes downwards. -/
lemma slope_neg {G Y : ℝ} (hG : 100 ≤ G) (hY : Y = G ^ 3 / 12000) :
    slopeAt (G * Y) (1 / 2) (1 / 6) (1 / 12) (1 / 4)
      (Y + 7 / 8) (Y + 13 / 8) (Y + 9 / 4) (Y + 11 / 4) < 0 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ G = 100 + x := ⟨G - 100, by linarith, by ring⟩
  have h1 : 0 < (100 + x) ^ 3 + 10500 := by positivity
  have h2 : 0 < (100 + x) ^ 3 + 19500 := by positivity
  have h3 : 0 < (100 + x) ^ 3 + 27000 := by positivity
  have h4 : 0 < (100 + x) ^ 3 + 33000 := by positivity
  have e1 : Y + 7 / 8 = ((100 + x) ^ 3 + 10500) / 12000 := by rw [hY]; ring
  have e2 : Y + 13 / 8 = ((100 + x) ^ 3 + 19500) / 12000 := by rw [hY]; ring
  have e3 : Y + 9 / 4 = ((100 + x) ^ 3 + 27000) / 12000 := by rw [hY]; ring
  have e4 : Y + 11 / 4 = ((100 + x) ^ 3 + 33000) / 12000 := by rw [hY]; ring
  have key : slopeAt ((100 + x) * Y) (1 / 2) (1 / 6) (1 / 12) (1 / 4)
      (Y + 7 / 8) (Y + 13 / 8) (Y + 9 / 4) (Y + 11 / 4) =
      -(247*x^12 + 273400*x^11 + 138192000*x^10 + 42150480000*x^9 + 8633083500000*x^8 + 1249392480000000*x^7 + 130799305344000000*x^6 + 9959230406400000000*x^5 + 545706670332000000000*x^4 + 20892489378880000000000*x^3 + 526903441744000000000000*x^2 + 7772045750400000000000000*x^1 + 49684199928672000000000000*x^0) / (128 * (((100 + x) ^ 3 + 10500) * ((100 + x) ^ 3 + 19500) *
        ((100 + x) ^ 3 + 27000) * ((100 + x) ^ 3 + 33000))) := by
    rw [e1, e2, e3, e4, hY]
    simp only [slopeAt, dprice]
    field_simp
    ring
  rw [key, neg_div, neg_lt_zero]
  positivity

/-- continuation values that make the design point an equilibrium -/
noncomputable def cont (K Y : ℝ) : Fin 4 → ℝ :=
  ![Real.log (1 / 2) / K - Real.log (Y + 7 / 8), Real.log (1 / 6) / K - Real.log (Y + 13 / 8),
    Real.log (1 / 12) / K - Real.log (Y + 9 / 4), Real.log (1 / 4) / K - Real.log (Y + 11 / 4)]

lemma wt_design {K q c : ℝ} (hK : K ≠ 0) (hq : 0 < q) :
    wt K (Real.log q / K - Real.log c) c = q := by
  unfold wt
  rw [show K * (Real.log c + (Real.log q / K - Real.log c)) = Real.log q by field_simp; ring,
    Real.exp_log hq]

/-- values of the recursion at the design point -/
lemma design {K Y : ℝ} (hK : K ≠ 0) :
    c3 (Y + 11 / 4) = Y + 9 / 4 ∧ c2 K (cont K Y) (Y + 11 / 4) = Y + 13 / 8 ∧
    c1 K (cont K Y) (Y + 11 / 4) = Y + 7 / 8 ∧ c0 K (cont K Y) (Y + 11 / 4) = Y ∧
    w1 K (cont K Y) (Y + 11 / 4) = 1 / 2 ∧ w2 K (cont K Y) (Y + 11 / 4) = 1 / 6 ∧
    w3 K (cont K Y) (Y + 11 / 4) = 1 / 12 ∧ w4 K (cont K Y) (Y + 11 / 4) = 1 / 4 := by
  have k3 : c3 (Y + 11 / 4) = Y + 9 / 4 := by unfold c3; ring
  have h4 : w4 K (cont K Y) (Y + 11 / 4) = 1 / 4 := wt_design hK (by norm_num)
  have h3 : w3 K (cont K Y) (Y + 11 / 4) = 1 / 12 := by
    unfold w3; rw [k3]; exact wt_design hK (by norm_num)
  have k2 : c2 K (cont K Y) (Y + 11 / 4) = Y + 13 / 8 := by
    unfold c2; rw [k3, h3, h4]; unfold price; ring
  have h2 : w2 K (cont K Y) (Y + 11 / 4) = 1 / 6 := by
    unfold w2; rw [k2]; exact wt_design hK (by norm_num)
  have k1 : c1 K (cont K Y) (Y + 11 / 4) = Y + 7 / 8 := by
    unfold c1; rw [k2, h2, h3, h4]; unfold price; ring
  have h1 : w1 K (cont K Y) (Y + 11 / 4) = 1 / 2 := by
    unfold w1; rw [k1]; exact wt_design hK (by norm_num)
  refine ⟨k3, k2, k1, ?_, h1, h2, h3, h4⟩
  unfold c0; rw [k1, h1, h2, h3, h4]; unfold price; ring

/-- three equilibria at the design -/
theorem three {β δ due G Y : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hG : 100 ≤ G) (hY : Y = G ^ 3 / 12000) :
    ThreeEquilibria (eco β δ due Y hδ (cont (G * Y) Y)) (logit (G * Y)) Real.log := by
  have hY80 : 80 < Y := by
    rw [hY, lt_div_iff₀ (by norm_num)]
    have : (100 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    linarith
  set K := G * Y with hK
  have hK0 : K ≠ 0 := by positivity
  set z := Y + 11 / 4 with hz
  obtain ⟨k3, k2, k1, k0, h1, h2, h3, h4⟩ := design (K := K) (Y := Y) hK0
  rw [← hz] at k3 k2 k1 k0 h1 h2 h3 h4
  set F : ℝ → ℝ := c0 K (cont K Y) with hF
  have hder : HasDerivAt F _ z := hasDerivAt_c0 (by linarith)
  rw [h1, h2, h3, h4, k1, k2, k3, hz] at hder
  have hneg := slope_neg hG hY
  have hcont : ContinuousOn F (Set.Icc (Y + 2) (Y + 4)) := fun t ht =>
    (hasDerivAt_c0 (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hslope : ∀ᶠ r in nhdsWithin z {z}ᶜ, slope F z r < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hder).eventually (gt_mem_nhds hneg)
  have hsl : ∀ r, slope F z r = (F r - Y) / (r - z) := fun r => by rw [slope_def_field, k0]
  obtain ⟨a, ha0, haz, haF⟩ : ∃ a, Y + 2 < a ∧ a < z ∧ Y < F a := by
    have q1 : ∀ᶠ r in nhdsWithin z (Set.Iio z), slope F z r < 0 :=
      hslope.filter_mono (nhdsWithin_mono z fun r hr => ne_of_lt hr)
    have q2 : ∀ᶠ r in nhdsWithin z (Set.Iio z), r ∈ Set.Ioo (Y + 2) z :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨r, r1, r2⟩ := (q1.and q2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [r2.2])))
  obtain ⟨b, hzb, hb1, hbF⟩ : ∃ b, z < b ∧ b < Y + 4 ∧ F b < Y := by
    have q1 : ∀ᶠ r in nhdsWithin z (Set.Ioi z), slope F z r < 0 :=
      hslope.filter_mono (nhdsWithin_mono z fun r hr => ne_of_gt hr)
    have q2 : ∀ᶠ r in nhdsWithin z (Set.Ioi z), r ∈ Set.Ioo z (Y + 4) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨r, r1, r2⟩ := (q1.and q2).exists
    refine ⟨r, r2.1, r2.2, ?_⟩
    rw [hsl] at r1
    by_contra hcon
    exact absurd r1 (not_lt.2 (div_nonneg (by linarith) (by linarith [r2.1])))
  have hlo : F (Y + 2) < Y := by linarith [(c0_mem (K := K) (e := cont K Y) (Y + 2)).2]
  have hhi : Y < F (Y + 4) := by linarith [(c0_mem (K := K) (e := cont K Y) (Y + 4)).1]
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := intermediate_value_Ioo ha0.le
    (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith))) ⟨hlo, haF⟩
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := intermediate_value_Ioo hb1.le
    (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) ⟨hbF, hhi⟩
  obtain ⟨e₁, he₁, m₁⟩ := equilibrium_of_root (due := due) hβ hδ s3
  obtain ⟨e₂, he₂, m₂⟩ := equilibrium_of_root (due := due) hβ hδ k0
  obtain ⟨e₃, he₃, m₃⟩ := equilibrium_of_root (due := due) hβ hδ t3
  refine ⟨e₁, e₂, e₃, he₁, he₂, he₃, ?_, ?_, ?_⟩
  · intro h; rw [h, m₂] at m₁; linarith
  · intro h; rw [h, m₃] at m₂; linarith
  · intro h; rw [h, m₃] at m₁; linarith

/-- curvature bound for logarithmic utility on `[Y, Y + 4]` -/
lemma nearLinear_log {Y : ℝ} (hY : 0 < Y) :
    Economy.NearLinear Real.log (1 / Y) (4 / Y ^ 2) (Set.Icc Y (Y + 4)) := by
  intro c hc c' hc'
  have hd : ∀ t ∈ Set.Icc Y (Y + 4),
      HasDerivWithinAt (Economy.bend Real.log (1 / Y)) (t⁻¹ - 1 / Y * 1) (Set.Icc Y (Y + 4)) t :=
    fun t ht => ((Real.hasDerivAt_log (by linarith [ht.1])).sub
      ((hasDerivAt_id' t).const_mul (1 / Y))).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc Y (Y + 4), ‖t⁻¹ - 1 / Y * 1‖ ≤ 4 / Y ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [Real.norm_eq_abs, show t⁻¹ - 1 / Y * 1 = -((t - Y) / (t * Y)) by field_simp; ring, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t - Y) * Y ≤ 4 * t := by nlinarith [ht.1, ht.2]
    nlinarith [this]
  have := (convex_Icc Y (Y + 4)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hc' hc
  simpa [Real.norm_eq_abs] using this

end Four

/-- **Order of the curvature threshold with four debt levels.** For every `G ≥ 100` there is a
logit economy with logarithmic utility, stakes index `κ m D size = 2 G`, curvature index
`κ η D size = 96000 / G²` and three equilibria. So the admissible curvature index falls at least as
fast as the inverse square of the stakes index. -/
theorem curvature_threshold_order {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (due : ℝ)
    {G : ℝ} (hG : 100 ≤ G) :
    ∃ (E : Economy (Fin 4) Unit Unit) (κ Y η : ℝ), 0 < κ ∧ 0 < Y ∧ 0 ≤ η ∧ E.β = β ∧ E.δ = δ ∧
      E.b0 = due ∧
      Economy.NearLinear Real.log (1 / Y) η (Set.Icc Y (Y + 4)) ∧
      (∀ j, 1 / 2 ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ 1 / 2 + 1 / 2) ∧
      (∀ p ∈ (Economy.box (1 / 2) (1 / 2) : Set (Fin 4 → ℝ)), ∀ x j,
        E.cons p x j ∈ Set.Icc Y (Y + 4)) ∧
      κ * (1 / Y) * (1 / 2) * E.size = 2 * G ∧ κ * η * (1 / 2) * E.size = 96000 / G ^ 2 ∧
      ThreeEquilibria E (logit κ) Real.log := by
  have hG0 : 0 < G := by linarith
  set Y : ℝ := G ^ 3 / 12000 with hY
  have hY0 : 0 < Y := by positivity
  refine ⟨Four.eco β δ due Y hδ (Four.cont (G * Y) Y), G * Y, Y, 4 / Y ^ 2, by positivity, hY0,
    by positivity, rfl, rfl, rfl, Four.nearLinear_log hY0, fun j => ?_, fun p hp x j => ?_, ?_, ?_,
    Four.three hβ hδ hG hY⟩
  · rw [Four.δEQ]; fin_cases j <;> simp <;> norm_num
  · have h : ∀ i, 1 / 2 ≤ p i ∧ p i ≤ 1 / 2 + 1 / 2 := fun i => hp i trivial
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    rw [Four.cons_eq]
    fin_cases j <;> simp <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [Four.size]; field_simp; norm_num
  · rw [Four.size, hY]; field_simp; norm_num

/-- **No constant bound on the curvature index gives uniqueness once there are four debt levels.**
For every `ε > 0` there is a logit economy with four debt levels, logarithmic utility and strictly
positive consumption at all admissible bids in which the index `κ η D size` is below `ε` and there
are three equilibria. Compare `Two.unique_of_feedback_lt`, where a constant bound is enough. -/
theorem no_constant_curvature_threshold {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (due : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Economy (Fin 4) Unit Unit) (κ Y η : ℝ), 0 < κ ∧ 0 < Y ∧ 0 ≤ η ∧ E.β = β ∧ E.δ = δ ∧
      E.b0 = due ∧
      Economy.NearLinear Real.log (1 / Y) η (Set.Icc Y (Y + 4)) ∧
      (∀ j, 1 / 2 ≤ E.δ * E.EQ j ∧ E.δ * E.EQ j ≤ 1 / 2 + 1 / 2) ∧
      (∀ p ∈ (Economy.box (1 / 2) (1 / 2) : Set (Fin 4 → ℝ)), ∀ x j,
        E.cons p x j ∈ Set.Icc Y (Y + 4)) ∧
      κ * η * (1 / 2) * E.size < ε ∧ ThreeEquilibria E (logit κ) Real.log := by
  have h0 : 0 < 96000 / ε := by positivity
  obtain ⟨E, κ, Y, η, a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a10, a11⟩ :=
    curvature_threshold_order hβ hδ due (G := 100 + 96000 / ε) (by linarith)
  refine ⟨E, κ, Y, η, a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_, a11⟩
  rw [a10, div_lt_iff₀ (by positivity)]
  have h1 : 96000 = ε * (96000 / ε) := by field_simp
  nlinarith [mul_pos hε h0, mul_pos hε hε]

end OR01
