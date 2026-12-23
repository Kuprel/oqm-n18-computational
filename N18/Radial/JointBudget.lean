import N18.Radial.JointSum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



open Threshold

namespace Offers

/-- For a fixed northern set the other three selections are unrestricted. -/
def meets (r : ℝ) (ps : List Patch) (d : Table → ℝ) (E : Set Frame) : Prop :=
  ∀ A : Set Table, MeasurableSet A → northTag ⁻¹' A = E →
    coupled r ps (slices A) ≤ ∫ x in A, d x ∂tableLaw

theorem paid_of_meets {p s : ℝ} {h : 1/2 ≤ p} {hq : p ≤ 53/100}
    {hs : s ∈ Icc (0:ℝ) 1} {E : Set Frame} (hE : Regular E)
    (c : meets (interpolation p) highPairs (required h hq (tilt s hs)) E) :
    paid h hq hs E := by
  let u := tilt s hs
  have hi := excess_int h hq u E
  obtain ⟨A,ha,he,hb⟩ := best_attained hE.1 hi
  have hl := c A ha he
  rw [← coupled_eq ((Bool.and_eq_true _ _).mp high_check).1 _ ha he hE] at hl
  have hc : (∫ x in A, excess h hq u E x ∂tableLaw) ≤ 0 := by
    unfold excess
    rw [integral_sub (charge_int h hq E).integrableOn (demand_integrable h hq u).integrableOn,
      sub_nonpos]
    simp_rw [charge_eq]
    exact hl
  rw [hb,best_score hE.1 hi,budget_eq,sub_nonpos,cost_eq _ _ hE.1 hE.2] at hc
  exact hc

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

theorem paid_of_meets {p s : ℝ} {h : 1/2 ≤ p} {hq : p ≤ 107/200}
    {hs : s ∈ Icc (0:ℝ) 1} {E : Set Frame} (hE : Regular E)
    (c : meets (t p) outerPairs (needed h hq (tilt s hs)) E) :
    paid h hq hs E := by
  let u := tilt s hs
  have hi := excess_int h hq u E
  obtain ⟨A,ha,he,hb⟩ := best_attained hE.1 hi
  have hl := c A ha he
  rw [← coupled_eq ((Bool.and_eq_true _ _).mp outer_check).1 _ ha he hE] at hl
  have hc : (∫ x in A, excess h hq u E x ∂tableLaw) ≤ 0 := by
    unfold excess
    rw [integral_sub (quote_int h hq E).integrableOn (needed_int h hq u).integrableOn,
      sub_nonpos]
    exact hl
  rw [hb,best_score hE.1 hi,budget_eq,sub_nonpos,cost_eq _ _ hE.1 hE.2] at hc
  exact hc

end Bridge
end
end N18.Interpolation.LabelLaw.Ball
