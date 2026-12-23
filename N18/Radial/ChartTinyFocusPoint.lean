import N18.Radial.ChartTinyFocusView

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

theorem raw_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.point g).raw.interval.Holds
      (zCoord (T.starRotation B.L.choice) (B.L.proj T x.1.1) (B.L.angle T x.1.1)) := by
  let D := Shifted.turn g B.L.choice
  have er : (B.point g).raw = (D.h.prod (B.point g).f).add (D.w.prod (B.point g).side) := by
    simp only [D,point,cell,Shifted.Cell.point]
  rw [er,Fast.Word.add_ok,Fast.Word.prod_ok,Fast.Word.prod_ok]
  exact ((turn_h h _).mul (f_ok h hx)).add ((turn_w h _).mul (side_ok h hg hx))

theorem num_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.point g).num.interval.Holds
      (xCoord (T.starRotation B.L.choice) (B.L.proj T x.1.1) (B.L.angle T x.1.1)) := by
  let D := Shifted.turn g B.L.choice
  have er : (B.point g).num = (D.w.prod (B.point g).f).sub (D.h.prod (B.point g).side) := by
    simp only [D,point,cell,Shifted.Cell.point]
  rw [er,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,xCoord,
    show (T.starRotation B.L.choice).ε = 1 from rfl,one_mul]
  exact ((turn_w h _).mul (f_ok h hx)).sub ((turn_h h _).mul (side_ok h hg hx))

theorem e_ok (B : Patch) (g : Base) :
    (B.point g).e.interval.Holds (sign B.L.e) := by
  simp only [point,cell,Shifted.Cell.point,Fast.Word.flip_ok,Fast.Word.one_ok]
  simpa only [mul_one] using one_ok.flip B.L.e

theorem raw_z (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    ((B.point g).raw.flip B.L.e).interval.Holds (Hats.height x.1.1) := by
  rw [Fast.Word.flip_ok,B.L.height hg.1 hx.1]
  exact (raw_ok h hg hx).flip _

theorem z_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.point g).z.interval.Holds (Hats.height x.1.1) := by
  have ez : (B.point g).z = ((B.point g).raw.flip B.L.e).clamp := by
    simp only [point,cell,Shifted.Cell.point]
  rw [ez,Fast.Word.clamp_ok]
  exact (raw_z h hg hx).clamp ⟨abs_nonneg _,zed_bound _⟩

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
