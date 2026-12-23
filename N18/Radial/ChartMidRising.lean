import N18.Radial.ChartMidScreen

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real Mesh

namespace Site

variable {w : Site} {a b s : ℝ}

theorem rising (hw : w.Valid) (hs : |s| ≤ 1) (k : Bool) (y : ℝ) :
    Chord.Support (fun x => s*coord w.c w.t k x y) 1 a b := by
  let A := axial w.c w.t k
  let B := transverse w.c w.t k
  intro x _
  refine ⟨(fun u => s*(A*sin u + B*cos u*cos y)),
    (fun u => s*(A*cos u + B*(-sin u)*cos y)),
    (fun u => -(s*coord w.c w.t k u y)),rfl,le_rfl,le_rfl,by fun_prop,?_⟩
  intro t _
  have z := (Real.hasDerivAt_sin t).const_mul A
  have g := ((Real.hasDerivAt_cos t).const_mul B).mul_const (cos y)
  refine ⟨(z.add g).const_mul s,?_,?_⟩
  · convert (((Real.hasDerivAt_cos t).const_mul A).add
      (((Real.hasDerivAt_sin t).neg.const_mul B).mul_const (cos y))).const_mul s using 1
    all_goals first | rfl | unfold coord A B; ring
  · apply neg_le_neg
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (coord_bound hw _ _ _)

theorem lateral (hw : w.Valid) (hs : |s| ≤ 1) (k : Bool) (x : ℝ) :
    Chord.Support (fun y => s*coord w.c w.t k x y) 1 a b := by
  let A := axial w.c w.t k * sin x
  let B := transverse w.c w.t k * cos x
  intro y _
  refine ⟨(fun u => s*(A+B*cos u)),(fun u => s*(B*(-sin u))),
    (fun u => -(s*(B*cos u))),rfl,le_rfl,le_rfl,by fun_prop,?_⟩
  intro t _
  refine ⟨(((Real.hasDerivAt_cos t).const_mul B).const_add A).const_mul s,?_,?_⟩
  · convert ((Real.hasDerivAt_sin t).neg.const_mul B).const_mul s using 1
    all_goals first | rfl | ring
  · apply neg_le_neg
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (by positivity) hs).trans ?_
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    unfold B
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (trans_bound hw _)

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
