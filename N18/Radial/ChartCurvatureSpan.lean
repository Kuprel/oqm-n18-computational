import N18.Radial.ChartCurvatureTriple

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

structure Span where
  h : Interval
  w : Interval
  v : Interval
  r : Interval
  mass : Bool → Triple

namespace Span
variable (A : Span)

structure Covers (s : State) : Prop where
  h : A.h.Holds s.h
  w : A.w.Holds s.w
  v : A.v.Holds s.v
  r : A.r.Holds s.r
  mass : ∀ b, (A.mass b).Covers (s.mass b)

def axis := Triple.moving A.h A.w A.v A.r
def basic (b : Bool) := (A.mass b).pack A.v A.r
def shifted (b : Bool) := ((A.mass b).mul A.axis).pack A.v A.r

def vector : Cache24 Interval :=
  Cache24.record fun i =>
    let q := A.basic i.1 i.2.2
    ![q,A.h.mul q,A.w.mul q,A.shifted i.1 i.2.2] i.2.1

variable {A} {s : State}

theorem Covers.coeff (h : A.Covers s) (i : Index) :
    (Cache24.read A.vector i).Holds (s.coeff i) := by
  rcases i with ⟨b,i,j⟩
  rw [vector,Cache24.read_record]
  have v := (h.mass b).pack h.v h.r j
  fin_cases i
  · exact v
  · exact h.h.mul v
  · exact h.w.mul v
  · exact ((h.mass b).mul (Triple.moving_ok h.h h.w h.v h.r)).pack h.v h.r j

end Span

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
