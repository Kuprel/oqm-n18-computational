import N18.Radial.ChartCurvatureScale

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

def center (X : Interval) := (X.a+X.b)/2
def radius (X : Interval) := X.b-center X

theorem center_ok {X : Interval} {x : ℝ} (h : X.Holds x) :
    |x-real (center X)| ≤ real (radius X) := by
  have eq (a b : ℤ) : real (a-b) = real a - real b := by
    rw [sub_eq_add_neg,real_add,real_neg,sub_eq_add_neg]
  rw [abs_le,radius,eq]
  have g : real (center X + center X) ≤ real (X.a+X.b) := real_le (by unfold center;omega)
  rw [real_add,real_add] at g
  constructor <;> linarith only [h.1,h.2,g]

def normCap (M : Metric) (i : Index) := lengthBound (entry M i i).b

def limit (M : Metric) (v : Cache24 Interval) :=
  let q := Cache24.record fun i => center (Cache24.read v i)
  lengthBound (squareBound M q) +
    ∑ i, up (radius (Cache24.read v i) * normCap M i) unit

theorem limit_ok (B : Index → Wave) (D : Rotation) (v : Cache24 Interval)
    (u : Index → ℝ) (h : ∀ i, (Cache24.read v i).Holds (u i)) :
    (∫ R, |signal B u D R| ∂uniform) ≤ real (limit (matrix B) v) := by
  let q := Cache24.record fun i => center (Cache24.read v i)
  have r (i) : |u i - real (Cache24.read q i)| ≤ real (radius (Cache24.read v i)) := by
    simpa only [q,Cache24.read_record] using center_ok (h i)
  have w := (squareBound_ok B q).trans (lengthBound_ok _)
  have l (i) : (gram (B i) (B i) : ℝ) ≤ real (normCap (matrix B) i)^2 :=
    (entry_ok B i i).2.trans (lengthBound_ok _)
  refine (enclosure B _ _ u _ D r (lengthBound_pos _) w (fun _ => lengthBound_pos _) l).trans ?_
  simp only [limit,real_add,real_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => (Fixed.product _ _).2)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
