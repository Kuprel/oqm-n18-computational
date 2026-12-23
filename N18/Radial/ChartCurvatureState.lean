import N18.Radial.ChartCurvaturePath

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

structure State where
  h : ℝ
  w : ℝ
  ε : ℝ
  v : ℝ
  r : ℝ
  mass : Bool → Two

namespace State
variable (s : State)

def X (R : Frame) := s.h * zed R + s.ε * s.w * east R
def Y (R : Frame) := s.w * zed R - s.ε * s.h * east R

def axial := Two.moving s.h s.w s.v s.r
def path (R : Frame) := Two.moving (s.X R) (s.Y R) s.v s.r

def part (p : Box.Three) (m : Two) (R : Frame) :=
  ((m.mul ((s.path R).poly p.base)).add
    ((Two.mk (zed R) 0 0).mul (m.mul ((s.path R).poly p.lat)))).add
    ((m.mul s.axial).mul ((s.path R).poly p.axis))

def curve (p : Bool → Box.Three) (R : Frame) :=
  (s.part (p true) (s.mass true) R).add (s.part (p false) (s.mass false) R)

def coeff (i : Index) :=
  amps s.h s.w ((s.mass i.1).pack s.v s.r)
    (((s.mass i.1).mul s.axial).pack s.v s.r) i.2

theorem part_f (p : Box.Three) (m : Two) (R : Frame) :
    (s.part p m R).f = m.f * p.eval (s.X R) (zed R) s.h := by
  simp only [part,Box.Three.eval,Two.add,Two.mul,Two.poly,path,axial,Two.moving]
  ring

theorem part_k (p : Box.Three) (m : Two) (R : Frame) :
    (s.part p m R).k = bend p (m.pack s.v s.r) ((m.mul s.axial).pack s.v s.r)
       (s.X R) (s.Y R) (zed R) := by
  have h (m : Two) : ((Two.mk (zed R) 0 0).mul m).k = zed R*m.k := by simp [Two.mul]
  simp only [part,Two.add,path,h,Two.pack_eq,bend]

theorem curve_k (p : Bool → Box.Three) (R : Frame) (h : s.h^2+s.w^2=1) (u : s.ε^2=1) :
    (s.curve p R).k = signal (basis p) s.coeff ⟨s.h,s.w,s.ε,h,u⟩ R := by
  refine Eq.trans ?_ (basis_eq p (fun b => (s.mass b).pack s.v s.r)
    (fun b => ((s.mass b).mul s.axial).pack s.v s.r) ⟨s.h,s.w,s.ε,h,u⟩ R).symm
  simp only [curve,Two.add,part_k,Fintype.sum_bool,Rotation.along,Rotation.slope,X,Y,add_comm]

end State

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
