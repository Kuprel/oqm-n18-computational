import N18.Radial.ChartCurvatureSigns

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

def fold (R : Frame) := if 0 ≤ zed R then (1:ℝ) else -1

theorem fold_abs (R : Frame) : |fold R| = 1 := by unfold fold; split <;> simp

theorem fold_meas : Measurable fold :=
  Measurable.ite (measurableSet_le measurable_const zed_cont.measurable)
    measurable_const measurable_const

def profiles (B T : Ball.Data) (s b : Bool) :=
  Box.Three.ofData (if b then T else B) s

def value (P : Bool → Bool → Box.Three) (tilt : Bool) (d c y : ℝ) (x : Table) :=
  (track x.2 tilt d c y).curve (P x.1.2) x.1.1

def readout (P : Bool → Bool → Box.Three) (tilt : Bool) (d c y : ℝ)
    (j : Two → ℝ) (x : Table) :=
  fold x.1.1 * j (value P tilt d c y x)

theorem value_eq (P : Bool → Bool → Box.Three) (tilt : Bool) (d c y : ℝ)
    (s a : Bool) (R : Frame) :
    (value P tilt d c y ((R,s),a)).f =
      (c/d + sign a*c*Real.sin y) * (P s true).eval ((track a tilt d c y).X R) (zed R) (H a c y) +
      (1-c/d) * (P s false).eval ((track a tilt d c y).X R) (zed R) (H a c y) := by
  simp only [value,State.curve,Two.add,State.part_f]
  rfl

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
