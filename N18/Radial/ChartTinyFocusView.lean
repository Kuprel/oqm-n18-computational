import N18.Radial.ChartTinyFocusCover
import N18.Radial.ChartTinyFocusData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval

theorem den_ok {g : Base} {T : Tilt} (h : Arch.Setup g T) (a : Bool) :
    (Shifted.den g a).interval.Holds (T.den a) := by
  rw [Shifted.den,Fast.Word.add_ok,Fast.Word.one_ok,Fast.Word.prod_ok,Fast.Word.flip_ok]
  exact one_ok.add ((h.1.flip a).mul h.2.1)

theorem turn_h {g : Base} {T : Tilt} (h : Arch.Setup g T) (a : Bool) :
    (Shifted.turn g a).h.interval.Holds (T.starRotation a).h := by
  simp only [Shifted.turn,Fast.Word.prod_ok,Fast.Word.add_ok,Fast.Word.flip_ok,
    Fast.Word.positive_ok,Tilt.starRotation,div_eq_mul_inv]
  exact (h.2.1.add (h.1.flip a)).mul ((den_ok h a).positive (T.den_low a))

theorem turn_w {g : Base} {T : Tilt} (h : Arch.Setup g T) (a : Bool) :
    (Shifted.turn g a).w.interval.Holds (T.starRotation a).w := by
  simp only [Shifted.turn,Fast.Word.prod_ok,Fast.Word.normal_ok,Fast.Word.positive_ok,
    Tilt.starRotation,div_eq_mul_inv]
  have hc : |T.c| ≤ 1 := by rw [abs_of_nonneg T.bias.1]; linarith only [T.bias.2]
  have ht : |T.t| ≤ 1 := by rw [abs_of_nonneg T.tilt.1]; exact T.tilt.2
  exact ((h.1.normal hc).mul (h.2.1.normal ht)).mul ((den_ok h a).positive (T.den_low a))

namespace Patch

def cell (B : Patch) : Shifted.Cell := ⟨⟨B.band,B.F.l,B.F.u⟩,B.L.e,B.L.choice⟩

def point (B : Patch) (g : Base) := B.cell.point g

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

theorem f_ok (_h : Arch.Setup g T) (hx : x ∈ B.slab.points T) :
    (B.point g).f.interval.Holds (B.L.proj T x.1.1) := by
  change (B.band.shift B.F.l B.F.u).interval.Holds _
  rw [band,Arch.shifted g]
  have hy : (Cap.envelope B.F.l B.F.u).Holds (B.L.y T x.1.1) :=
    Cap.envelope_ok ⟨hx.2.2.1.1.le,hx.2.2.1.2⟩
  have hr := (Series.coefficient_ok B.L.ring.C.root).add (hy.flip B.L.ring.pos)
  rw [← B.L.proj_eq] at hr
  exact hr.clamp (rect_range _ _).1

theorem lon_ok (hg : B.Good) (hx : x ∈ B.slab.points T) :
    B.band.a.lon.interval.Holds (Real.cos (Real.pi * B.L.angle T x.1.1)) := by
  rw [band,Arch.directions,Arch.longitude_window]
  exact Dyadic.band_ok (Nat.le_succ B.j) hg.2.1 hx.2.2.2

theorem side_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.point g).side.interval.Holds (side (B.L.proj T x.1.1) (B.L.angle T x.1.1)) := by
  have es : (B.point g).side = (B.point g).f.normal.prod B.band.a.lon := by
    simp only [point,cell,Shifted.Cell.point]
  rw [es,Fast.Word.prod_ok,Fast.Word.normal_ok]
  have hi : B.L.proj T x.1.1 ∈ Icc (0:ℝ) 1 := (rect_range _ _).1
  exact ((f_ok h hx).normal (by rw [abs_of_nonneg hi.1]; exact hi.2)).mul (lon_ok hg hx)

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
