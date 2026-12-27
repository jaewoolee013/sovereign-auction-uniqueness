import OR03LimitTail

/-! Uniform price convergence on every allowed menu, including the last unit.
The per-unit estimate is simultaneous, not just pointwise in t. -/
open Filter Topology
namespace OR03.Full.ContinuousDebt
noncomputable section

lemma continuum_mass {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    q false t * ((20-t)/20) =
      4/5 * ((20-t)/20) - 2/5 * min ((20-t)/20) (3/5) := by
  rcases le_total t 8 with h|h
  · simp only [q, Bool.false_eq_true, ite_false, min_eq_left h,
      min_eq_right (show (3:ℝ)/5 ≤ (20-t)/20 by linarith)]
    have hp : 0 < 20 - t := by linarith
    field_simp
    ring
  · rw [q_low t h, min_eq_left (by linarith [ht.2])]
    ring

lemma price_stability {p q₀ D S A C h : ℝ} (hd : 1/2 ≤ D)
    (hlo : S - h/20 ≤ D) (hup : D ≤ S)
    (hb : 2/5 ≤ q₀ ∧ q₀ ≤ 4/5) (hr : |A - C| ≤ 2/5*h)
    (h₁ : p * D = 4/5 * D - 2/5 * A) (h₂ : q₀ * S = 4/5 * S - 2/5 * C) :
    |p - q₀| ≤ 9/25*h := by
  have hl : -(h/50) ≤ (4/5-q₀)*(D-S) := by
    have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (show S ≤ D + h/20 by linarith))
      (sub_nonneg.mpr hb.2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hup)]
  have hu : (4/5-q₀)*(D-S) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2) (sub_nonpos.mpr hup)
  obtain ⟨ra,rb⟩ := abs_le.mp hr
  have hx : |(p-q₀)*D| ≤ 9/50*h := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (show 0 < D by linarith)] at hx
  linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (p-q₀))]

variable {n : ℕ} {B : Fin (n+2) → ℝ} (hB : StrictMono B) (h0 : B 0 = 0)
  (hT : B (Fin.last (n+1)) = 10) {t h H L : ℝ}

include hB h0 hT

theorem price_high (hH : 42 ≤ H) (ht : t ≤ 10) :
    txn B (w B) H t = q true t := by
  have r : risky B (H-32) = 0 := by
    have he : ∀ x, z B x ≤ H-32 :=
      fun _ => (FiniteDebt.bounds_ten hB hT _).trans (by linarith)
    simp only [risky, fun x => not_lt.mpr (he x), ↓reduceIte, expect_const]
  have hd := sold_half hB h0 hT ht
  have hh := price_mass hB h0 hT H ht
  rw [r, min_eq_right (by linarith), mul_zero, sub_zero] at hh
  exact mul_right_cancel₀ (show sold B t ≠ 0 by linarith) hh

theorem price_low (hy : Approx (z B) h) (hL : |L-40| ≤ 7*h) (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    |txn B (w B) L t - q false t| ≤ 9/25*h := by
  obtain ⟨lo,up⟩ := sold_bound hB h0 hT hy ht
  have hd : |sold B t - (20-t)/20| ≤ 2/5*h := by
    rw [abs_le]; constructor <;> linarith [hy.size.1]
  have r := risky_bound hy (c:=L-32) (by rwa [show L-32-8 = L-40 by ring])
  exact price_stability (sold_half hB h0 hT ht.2) lo up (q_bounds false t) (joint_bound hd r)
    (price_mass hB h0 hT _ ht.2) (continuum_mass ht)

theorem uniform_quotes (mesh : Limit.MeshLE (Set.range B) h) (hs : 0 ≤ h ∧ h ≤ 1/20)
    (hH : 42 ≤ H) (hL : |L-40| ≤ 7*h) (ht : t ∈ Set.Ioc (0:ℝ) 10) :
    txn B (w B) H t = q true t ∧ |txn B (w B) L t - q false t| ≤ 9/25*h ∧
    11/50 ≤ txn B (w B) H t - txn B (w B) L t ∧
    |sold B t - ν.real {x | t ≤ x}| ≤ h/20 := by
  have hy := floor_approx hB h0 hT mesh hs
  have e := price_high hB h0 hT hH ht.2
  have a := price_low hB h0 hT hy hL ht
  have b := sold_bound hB h0 hT hy ht
  have d : 6/25 ≤ q true t - q false t := (fullMultiplicity.2.2.2.2 t ht).2
  refine ⟨e,a,?_,?_⟩
  · linarith [(abs_le.mp a).2,hs.2]
  · rw [sale_measure ht, abs_le]; constructor <;> linarith [b.1,b.2,hs.1]

end
end OR03.Full.ContinuousDebt
