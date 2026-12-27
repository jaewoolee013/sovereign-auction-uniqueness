import OR03ExtraLimitBellman

/-! Implementation of the additional two-threshold root in the same
continuous-debt equilibrium predicate and under the same primitive process. -/
open MeasureTheory
namespace OR03.Full.Extra
open ContinuousDebt
noncomputable section

theorem continuousThird {c : ℝ} (hc : c ∈ Set.Icc (4:ℝ) (43/10)) (hr : residual c = 0) :
    Equilibrium (profile c) ∧ nextDefault (profile c) = (18-c)/20 ∧
    (∀ s, (profile c).rule s 0 = true) ∧
    ∀ t ∈ Set.Ioc (0:ℝ) 10, 1/2 ≤ ν.real {x | t ≤ (profile c).issue x} := by
  refine ⟨?_,Third.defaultRate hc,?_,?_⟩
  · refine ⟨measurable_id, fun s => ?_, ⟨Third.continuousRate hc,Third.antiRate hc⟩,
      fun t _ => Third.rateBounds hc t, fun x hx => ?_, fun x _ t ht u hu => ?_,
      fun b hb z _ S hf => ?_, fun b _ x hx z hz S hf => ?_, fun _ ht => Third.zeroProfit hc ht,
      fun b _ => ?_, fun s => ?_, fun s b _ => ?_, fun s b _ => ?_⟩
    · have he : {b | (profile c).rule s b = true} = Set.Iic (32+c - vd s) := by
        ext b
        change decide (vd s ≤ 32+c-b) = true ↔ b ≤ 32+c-vd s
        rw [decide_eq_true_eq]
        constructor <;> intro h <;> linarith
      rw [he]
      exact measurableSet_Iic
    · exact ⟨hx,measurableSet_Ioc,Set.Ioc_subset_Ioc le_rfl hx.2,prefix_size hx.1⟩
    · exact Third.antiRate hc (ht.2.trans hu.1.le)
    · have hp : 0 ≤ ∫ t in S, rate c t := integral_nonneg fun t => (Third.rateBounds hc t).1
      exact add_pos_of_pos_of_nonneg (by linarith [hb.2]) hp
    · by_cases he : z = x
      · subst z
        rw [Third.chosenEq c b hx.1]
        exact Third.bounded_deviation hc b x hx hf
      · exact (Third.strictDeviation hc b hx hz hf he).le
    · have he : (profile c).chosen b =ᵐ[ν] Third.payoff c b := by
        filter_upwards [supp] with x hx
        exact Third.chosenEq c b hx.1
      exact ⟨(Third.integrablePayoff hc b).congr he.symm,
        (Third.bellman hc hr b).trans (integral_congr_ae he.symm)⟩
    · fin_cases s <;> norm_num [profile,vd,cost]
    · exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩
    · by_cases he : vd s ≤ 32+c-b
      · simp [profile,he]
      · simp [profile,he]
  · intro s
    apply decide_eq_true
    have := hc.1
    fin_cases s <;> norm_num [vd] <;> linarith
  · intro t ht
    change 1/2 ≤ ν.real {x | t ≤ x}
    rw [sale_measure ht]
    linarith [ht.2]

end
end OR03.Full.Extra
