import N18.Radial.ChartCurvatureRegular

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

variable {Z : Type} [TopologicalSpace Z] {z : Z}

namespace State

structure Regular (S : Z → State) (z : Z) : Prop where
  h : ContinuousAt (fun t => (S t).h) z
  w : ContinuousAt (fun t => (S t).w) z
  e : ContinuousAt (fun t => (S t).ε) z
  v : ContinuousAt (fun t => (S t).v) z
  r : ContinuousAt (fun t => (S t).r) z
  mass : ∀ i, Two.Regular (fun t => (S t).mass i) z

namespace Regular

variable {S : Z → State} {R : Z → Frame} (d : Regular S z) (r : ContinuousAt R z)

include d r

theorem path_ok : Two.Regular (fun t => (S t).path (R t)) z := by
  have a := zed_cont.continuousAt.comp r
  have b := east_cont.continuousAt.comp r
  exact Two.Regular.moving
    ((d.h.mul a).add ((d.e.mul d.w).mul b))
    ((d.w.mul a).sub ((d.e.mul d.h).mul b)) d.v d.r

theorem part_ok (p : Box.Three) (b : Bool) :
    Two.Regular (fun t => (S t).part p ((S t).mass b) (R t)) z := by
  have u : Two.Regular (fun t => ⟨zed (R t),0,0⟩) z :=
    ⟨zed_cont.continuousAt.comp r,continuousAt_const,continuousAt_const⟩
  have a : Two.Regular (fun t => (S t).axial) z :=
    Two.Regular.moving d.h d.w d.v d.r
  have q := d.path_ok r
  exact (((d.mass b).mul (q.poly p.base)).add
    (u.mul ((d.mass b).mul (q.poly p.lat)))).add
      (((d.mass b).mul a).mul (q.poly p.axis))

theorem curve_ok (p : Bool → Box.Three) :
    Two.Regular (fun t => (S t).curve p (R t)) z :=
  (d.part_ok r (p true) true).add (d.part_ok r (p false) false)

end Regular
end State

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
