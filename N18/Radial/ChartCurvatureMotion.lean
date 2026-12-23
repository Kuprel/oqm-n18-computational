import N18.Radial.ChartCurvatureState

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

namespace State

structure At (S : ℝ → State) (x : ℝ) : Prop where
  dh : HasDerivAt (fun y => (S y).h) ((S x).v * (S x).w) x
  dw : HasDerivAt (fun y => (S y).w) (-((S x).v * (S x).h)) x
  de : HasDerivAt (fun y => (S y).ε) 0 x
  dv : HasDerivAt (fun y => (S y).v) (S x).r x
  dm : ∀ i, Two.At (fun y => (S y).mass i) x

variable {S : ℝ → State} {x : ℝ} (d : At S x)

include d

theorem At.ax : Two.At (fun y => (S y).axial) x := by
  refine ⟨d.dh,?_⟩
  simp only [axial,Two.moving]
  convert d.dv.mul d.dw using 1 <;> first | rfl | ring

theorem At.Xd (R : Frame) :
    HasDerivAt (fun y => (S y).X R) ((S x).v * (S x).Y R) x := by
  unfold X Y
  convert (d.dh.mul_const (zed R)).add ((d.de.mul d.dw).mul_const (east R)) using 1 <;>
    first | rfl | ring

theorem At.Yd (R : Frame) :
    HasDerivAt (fun y => (S y).Y R) (-((S x).v * (S x).X R)) x := by
  unfold X Y
  convert (d.dw.mul_const (zed R)).sub ((d.de.mul d.dh).mul_const (east R)) using 1 <;>
    first | rfl | ring

theorem At.pd (R : Frame) : Two.At (fun y => (S y).path R) x := by
  refine ⟨d.Xd R,?_⟩
  simp only [path,Two.moving]
  convert d.dv.mul (d.Yd R) using 1 <;> first | rfl | ring

theorem At.pt (p : Box.Three) (b : Bool) (R : Frame) :
    Two.At (fun y => (S y).part p ((S y).mass b) R) x :=
  (((d.dm b).mul ((d.pd R).poly p.base)).add
    ((Two.At.const (zed R)).mul ((d.dm b).mul ((d.pd R).poly p.lat)))).add
      (((d.dm b).mul d.ax).mul ((d.pd R).poly p.axis))

theorem At.curve_d (p : Bool → Box.Three) (R : Frame) :
    Two.At (fun y => (S y).curve p R) x :=
  (d.pt _ _ R).add (d.pt _ _ R)

end State

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
