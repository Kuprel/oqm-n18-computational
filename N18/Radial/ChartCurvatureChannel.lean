import N18.Radial.ChartCurvatureBasis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

abbrev Slot := Fin 4 × Fin 3
abbrev Index := Bool × Slot

def modes (p : Box.Three) (i : Slot) : Wave :=
  ![terms p.base i.2, mulX (terms p.lat i.2), mulY (terms p.lat i.2), terms p.axis i.2] i.1

def amps (h w : ℝ) (u f : Fin 3 → ℝ) (i : Slot) : ℝ :=
  ![u i.2, h*u i.2, w*u i.2, f i.2] i.1

def bend (p : Box.Three) (u f : Fin 3 → ℝ) (x y z : ℝ) :=
  curvature p.base u x y + z*curvature p.lat u x y + curvature p.axis f x y

theorem modes_eq (p : Box.Three) (u f : Fin 3 → ℝ) (D : Rotation) (R : Frame) :
    signal (modes p) (amps D.h D.w u f) D R =
      bend p u f (D.along R) (D.slope R) (zed R) := by
  unfold signal
  rw [Fintype.sum_prod_type]
  unfold bend
  rw [D.decomposed R, ← terms_eq, ← terms_eq, ← terms_eq]
  simp [modes,amps,wave_mulX,wave_mulY,Fin.sum_univ_succ]
  ring

def basis (p : Bool → Box.Three) (i : Index) := modes (p i.1) i.2

theorem basis_eq (p : Bool → Box.Three) (u f : Bool → Fin 3 → ℝ)
    (D : Rotation) (R : Frame) :
    signal (basis p) (fun i => amps D.h D.w (u i.1) (f i.1) i.2) D R =
      ∑ b, bend (p b) (u b) (f b) (D.along R) (D.slope R) (zed R) := by
  simp only [signal,Fintype.sum_prod_type,basis,← modes_eq]

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
