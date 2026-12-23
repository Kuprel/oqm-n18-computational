import N18.Radial.ChartTinyFocusAvailable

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

open Pole
variable {Q : Scenario} {r : TinyNative.Delta.Rates}

theorem ax_ok (h : Arch.Setup g T) (a : Bool) :
    ((g.c.add (g.t.flip a)).prod (Shifted.den g a).positive).interval.Holds
      (axial T.c T.t a) := by
  rw [Fast.Word.prod_ok,Fast.Word.add_ok,Fast.Word.flip_ok,Fast.Word.positive_ok,
    axial,div_eq_mul_inv]
  exact (h.1.add (h.2.1.flip a)).mul ((den_ok h a).positive (T.den_low a))

theorem mix_ok (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (a : Bool) :
    ((Fast.Word.one.sub (g.c.prod r.d)).prod (Shifted.den g a).positive).interval.Holds
      (Q.T.mix a Q.step) := by
  rw [Fast.Word.prod_ok,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,
    Fast.Word.positive_ok,Tilt.mix,div_eq_mul_inv,div_eq_mul_inv]
  exact (one_ok.sub (h.1.mul k.2.2)).mul ((den_ok h a).positive (Q.T.den_low a))

theorem rate_ok (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hx : x ∈ B.slab.points Q.T) :
    (B.cell.rate g r (B.point g)).interval.Holds (B.L.rate Q x.1.1) := by
  have he : ((B.point g).e.flip B.L.choice).interval.Holds (Q.T.eps x.1.1 B.L.choice) := by
    rw [Fast.Word.flip_ok,Tilt.eps,hx.1.2.2.1]
    exact (B.e_ok g).flip _
  have hf := f_ok h hx
  rw [Leg.proj,Tilt.star_rect,abs_of_pos (B.L.positive hg.1 hx.1)] at hf
  have hr := Slopes.merged_ok Q.T B.L.ring.C hx.2.1 B.L.choice Q.P Q.step hf (z_ok h hg hx)
    (ax_ok h B.L.choice) he (mix_ok h k B.L.choice)
  rw [Shifted.Cell.rate,k.1,k.2.1,
    show B.cell.p.b.k = Native.kind B.L.ring.C from rfl,Native.book_eq,Native.book_eq,
    store_eq,store_eq,Cap.FastCheck.mix_eq]
  exact hr

theorem opposite_flag (hx : x ∈ B.slab.points T) :
    T.eps x.1.1 (!B.L.choice) = sign (!B.band.flag) := by
  have e : B.L.choice = if B.L.e then B.band.flag else !B.band.flag := by
    have hb : B.band.flag = if B.L.ring.pos then B.band.dir else !B.band.dir := rfl
    rw [Leg.choice,hb,band,Arch.direction_eq]
    rfl
  rw [Tilt.eps,hx.1.2.2.1,e,show B.slab.L.e = B.L.e from rfl]
  cases B.L.e <;> cases B.band.flag <;> norm_num [sign]

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
