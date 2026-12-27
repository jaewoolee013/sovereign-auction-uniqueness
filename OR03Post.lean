import OR03TimingProb

/-! From the scalar price equation to actual post-observation trading.
    Default is the outside option, with no auction shock. The event on
    which a bid executes includes repayment, not just a hypothetical choice. -/
open MeasureTheory OR01 OR02
noncomputable section
namespace OR03.Timing
abbrev Stage {b : ℝ} (hb : 0 < b) (V Q : Val) (s i : I) :=
  coarseStage β δ (b+1) b delta_pos hb V Q s i

/-- One lot at each public history. No buybacks are possible at full maturity. -/
def bids {b : ℝ} (hb : 0 < b) (t : ℝ) : Quotes Unit :=
  ⟨⟨fun _ => t, fun _ => b, fun _ => hb.le⟩, ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩⟩

def fill (b t : ℝ) (j : I) : Outcome I Unit :=
  ⟨j, fun _ => ![0,b] j, fun _ => 0, t⟩

def pick (a c : ℝ) (ε : Shock) : I := if a + ε 0 < c + ε 1 then 1 else 0

def sale (b t a c : ℝ) (ε : Shock) := fill b t (pick a c ε)

variable {κ b t : ℝ} {V Q : Val} {u : ℝ → ℝ} {D : I → ℝ}

lemma pick_opt (a c : ℝ) (ε : Shock) :
    ![a,c] (pick a c ε) + ε (pick a c ε) = rep a c ε := by
  unfold rep pick
  split
  · next h => simp [max_eq_right h.le]
  · next h => simp [max_eq_left (le_of_not_gt h)]

lemma fill_ok (hb : 0 < b) (V Q : Val) (s i : I) (t : ℝ) (j : I) :
    Feasible (Stage hb V Q s i) (bids hb t) (fill b t j) := by
  left
  refine ⟨coarse_issue delta_pos hb s i j, ?_, fun _ => rfl⟩
  rw [coarse_resid, sub_zero]
  change (bids hb t).bid.Clears (![0,b] j) (fun _ => ![0,b] j) t
  refine ⟨⟨fun _ => ?_, fun _ => ?_, by simp, fun _ h => absurd h (lt_irrefl t),
    fun _ h => absurd h (lt_irrefl t)⟩, fun h => ⟨(),rfl,h⟩⟩
  · fin_cases j <;> simp [hb.le]
  · change ![0,b] j ≤ b
    fin_cases j <;> simp [hb.le]

lemma payment (hb : 0 < b) {s i : I} {o : Outcome I Unit}
    (H : Feasible (Stage hb V Q s i) (bids hb t) o) :
    cash (bids hb t) o = t * ![0,b] o.debt := by
  have h := cash_unique H (fill_ok hb V Q s i t o.debt) rfl
  rw [h]
  simp [cash, bids, fill]

lemma gross (hb : 0 < b) {s i : I} {o : Outcome I Unit}
    (H : Feasible (Stage hb V Q s i) (bids hb t) o) (ε : Shock) :
    payoff (Stage hb V Q s i) u (bids hb t) () ε o =
      ![v0 b u V i,v1 b u t V i] o.debt + ε o.debt := by
  unfold payoff
  rw [payment hb H, coarse_EV]
  change u (b+1 - 0 - ![0,b] i + t * ![0,b] o.debt) +
    β * ((V 0 o.debt + V 1 o.debt)/2) + ε o.debt = _
  generalize o.debt = j
  fin_cases j <;> simp [v0,v1]

lemma strict_mass (hκ : 0 < κ) (d a c : ℝ) :
    0 < (law κ).real {ε | d < rep a c ε ∧ pick a c ε = 1} := by
  let box : I → Set ℝ := ![Set.Iic (d-a),Set.Ioi (d-c)]
  have hin : Set.pi Set.univ box ⊆ {ε | d < rep a c ε ∧ pick a c ε = 1} := by
    intro ε h
    have h0 : ε 0 ≤ d-a := h 0 (Set.mem_univ _)
    have h1 : d-c < ε 1 := h 1 (Set.mem_univ _)
    exact ⟨lt_max_of_lt_right (by linarith), ite_eq_left (by linarith)⟩
  refine lt_of_lt_of_le ?_ (measureReal_mono hin)
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [law, Measure.pi_pi, Fin.prod_univ_two]
  change gumbel κ (Set.Iic (d-a)) * gumbel κ (Set.Ioi (d-c)) ≠ 0
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, gumbel_cdf hκ, gumbel_cdf hκ]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (Real.exp_pos _))))).ne'

lemma quote (hb : 0 < b) {x : ℝ} (hx : 0 < x) (hxb : x ≤ b) (t : ℝ) :
    (bids hb t).bid.IsPriceAt x t := by
  simpa [Book.IsPriceAt,Book.above,Book.atLeast,bids] using And.intro hx hxb

/-- Implementation of a post-observation Markov outcome.
    o is the optimal contingent repayment action, A the set of shocks opening the auction. -/
structure After (M : Measure Shock) (b : ℝ) (hb : 0 < b) (u : ℝ → ℝ) (t : ℝ)
    (D : I → ℝ) (V Q : Val) (q : Quotes Unit)
    (A : I → I → Set Shock) (o : I → I → Shock → Outcome I Unit) : Prop where
  excluded : ∀ s, D s = u (b+1) - cost b s + β*((D 0+D 1)/2)
  depth : q.bid.total = b ∧ q.ask.total = 0
  prices : ∀ x, 0 < x → x ≤ b → q.bid.IsPriceAt x t
  observed : ∀ s i, MeasurableSet (A s i)
  measurable : ∀ s i j, MeasurableSet {ε | (o s i ε).debt = j}
  clears : ∀ s i ε, Feasible (Stage hb V Q s i) q (o s i ε)
  optimal : ∀ s i ε z, Feasible (Stage hb V Q s i) q z →
    payoff (Stage hb V Q s i) u q () ε z ≤ payoff (Stage hb V Q s i) u q () ε (o s i ε)
  decision : ∀ s i ε, ε ∈ A s i ↔ D s < payoff (Stage hb V Q s i) u q () ε (o s i ε)
  integrable : ∀ s i, Integrable (fun ε => max (D s)
    (payoff (Stage hb V Q s i) u q () ε (o s i ε))) M
  value : ∀ s i, V s i = ∫ ε, max (D s) (payoff (Stage hb V Q s i) u q () ε (o s i ε)) ∂M
  lender : ∀ s i, Q s i = M.real (A s i)
  both : ∀ s i, 0 < Q s i ∧ Q s i < 1
  trades : ∀ s i x, 0 < x → x ≤ b → 0 < M.real {ε | ε ∈ A s i ∧ x ≤ (o s i ε).sold ()}
  zero : ∀ s i x p, q.bid.IsPriceAt x p →
    p * M.real {ε | ε ∈ A s i ∧ x ≤ (o s i ε).sold ()} =
      δ * ∫ ε in {ε | ε ∈ A s i ∧ x ≤ (o s i ε).sold ()},
        (Stage hb V Q s i).EQ (o s i ε).debt ∂M

lemma pick_meas (a c : ℝ) (j : I) : MeasurableSet {ε | pick a c ε = j} := by
  have hm : MeasurableSet {ε : Shock | a + ε 0 < c + ε 1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  fin_cases j
  · convert hm.compl using 1
    ext ε; simp [pick]
  · convert hm using 1
    ext ε; simp [pick]

def opening (b t : ℝ) (u : ℝ → ℝ) (D : I → ℝ) (V : Val) (s i : I) : Set Shock :=
  {ε | D s < rep (v0 b u V i) (v1 b u t V i) ε}

def policy (b t : ℝ) (u : ℝ → ℝ) (V : Val) (_s i : I) :=
  sale b t (v0 b u V i) (v1 b u t V i)

lemma sold_iff {x a c : ℝ} (hx : 0 < x) (hxb : x ≤ b) (ε : Shock) :
    x ≤ (sale b t a c ε).sold () ↔ pick a c ε = 1 := by
  change x ≤ ![0,b] (pick a c ε) ↔ _
  generalize pick a c ε = j
  fin_cases j <;> simp [hxb,not_le.mpr hx]

theorem implement (hκ : 0 < κ) (hb : 0 < b) (H : Post (law κ) b u t D V Q) :
    After (law κ) b hb u t D V Q (bids hb t) (opening b t u D V) (policy b t u V) := by
  have ok : ∀ s i ε, Feasible (Stage hb V Q s i) (bids hb t) (policy b t u V s i ε) :=
    fun s i ε => fill_ok hb V Q s i t _
  have pay : ∀ s i ε, payoff (Stage hb V Q s i) u (bids hb t) () ε (policy b t u V s i ε)
      = rep (v0 b u V i) (v1 b u t V i) ε := by
    intro s i ε
    rw [gross hb (ok s i ε)]
    exact pick_opt _ _ _
  have op : ∀ s i, MeasurableSet (opening b t u D V s i) :=
    fun s i => measurableSet_lt measurable_const (by unfold rep; fun_prop)
  have event : ∀ s i x, 0 < x → x ≤ b →
      {ε | ε ∈ opening b t u D V s i ∧ x ≤ (policy b t u V s i ε).sold ()} =
        opening b t u D V s i ∩ {ε | pick (v0 b u V i) (v1 b u t V i) ε = 1} := by
    intro s i x hx hxb
    ext ε
    exact and_congr_right fun _ => sold_iff hx hxb ε
  refine ⟨H.exclusion, by simp [Book.total,bids], fun _ hx hxb => quote hb hx hxb t, op,
    fun _ _ j => pick_meas _ _ j, ok, ?_, ?_, ?_, ?_, H.lender, ?_, ?_, ?_⟩
  · intro s i ε z hz
    rw [pay,gross hb hz]
    generalize z.debt = j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro s i ε
    rw [pay]
    rfl
  · intro s i
    simp only [pay]
    exact (integrable_const _).sup (emax_integrable
      (fun j => integrable_coordinate (integrable_gumbel κ) j) _ _)
  · intro s i
    simp only [pay]
    exact H.value s i
  · intro s i
    rw [H.lender]
    exact gumbel_prob hκ _ _ _
  · intro s i x hx hxb
    rw [event s i x hx hxb]
    exact strict_mass hκ _ _ _
  · intro s i x p hq
    have hx := lt_of_le_of_lt ((bids hb t).bid.above_nonneg p) hq.1
    have hxb : x ≤ b := by
      simpa [Book.total, bids] using hq.2.trans ((bids hb t).bid.atLeast_le_total p)
    have hp := hq.unique (quote hb hx hxb t)
    rw [event s i x hx hxb]
    have hm := (op s i).inter (pick_meas (v0 b u V i) (v1 b u t V i) 1)
    have eq : Set.EqOn (fun ε =>
        (Stage hb V Q s i).EQ (policy b t u V s i ε).debt)
        (fun _ => (Q 0 1 + Q 1 1) / 2)
        (opening b t u D V s i ∩ {ε | pick (v0 b u V i) (v1 b u t V i) ε = 1}) := by
      intro ε h
      have h1 : (policy b t u V s i ε).debt = 1 := h.2
      simp only [h1,coarse_EQ]
    rw [setIntegral_congr_fun hm eq,setIntegral_const,smul_eq_mul,hp]
    conv_lhs => lhs; rw [H.price]
    ring

/-- Price intervals retain a positive-probability transaction at every public history. -/
def Band (M : Measure Shock) (b : ℝ) (hb : 0 < b) (u : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ t ∈ Set.Ioo l r, ∃ D V Q q A o, After M b hb u t D V Q q A o

lemma liftBand (hκ : 0 < κ) (hb : 0 < b) {l r : ℝ} (H : InBand (law κ) b u l r) :
    Band (law κ) b hb u l r := by
  obtain ⟨p,hp,D',V',Q',H'⟩ := H
  exact ⟨p,hp,D',V',Q',_,_,_,implement hκ hb H'⟩

end OR03.Timing
