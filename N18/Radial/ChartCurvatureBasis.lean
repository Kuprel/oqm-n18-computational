import N18.Radial.ChartCheckedPortion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Box.Poly

def mulX (a : Wave) : Wave := a.map fun m => ⟨m.order, 0::m.poly⟩
def mulY (a : Wave) : Wave := a.map fun m => ⟨m.order+1, m.poly⟩

theorem wave_mulX (a : Wave) (D : Rotation) (R : Frame) :
    wave (mulX a) D R = D.along R * wave a D R := by
  induction a with
  | nil => simp [mulX]
  | cons m a ih =>
    simp only [mulX,List.map_cons,wave_cons,Term.read,Term.eval,val,Rat.cast_zero] at *
    rw [ih]
    ring

theorem wave_mulY (a : Wave) (D : Rotation) (R : Frame) :
    wave (mulY a) D R = D.slope R * wave a D R := by
  induction a with
  | nil => simp [mulY]
  | cons m a ih =>
    simp only [mulY,List.map_cons,wave_cons,Term.read,Term.eval,pow_succ] at *
    rw [ih]
    ring

def terms (p : P) : Fin 3 → Wave :=
  ![[⟨0,p⟩], [⟨1,diff p⟩], [⟨0,Power.scale (-1) (0::diff p)⟩, ⟨2,diff (diff p)⟩]]

def curvature (p : P) (u : Fin 3 → ℝ) (x y : ℝ) :=
  u 0 * val x p + u 1 * y * val x (diff p) +
    u 2 * (y^2 * val x (diff (diff p)) - x * val x (diff p))

theorem terms_eq (p : P) (u : Fin 3 → ℝ) (D : Rotation) (R : Frame) :
    (∑ i, u i * wave (terms p i) D R) =
      curvature p u (D.along R) (D.slope R) := by
  simp [Fin.sum_univ_succ,terms,Term.read,Term.eval,val_scale,val,curvature]
  ring

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
