import N18.Radial.ChartTinyFocusRate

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

theorem opposite_ok (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hx : x ∈ B.slab.points Q.T) :
    (B.cell.opposite g r (B.point g):ℝ) ≤ B.L.otherRate Q x.1.1 := by
  let a := !B.L.choice
  let e := !B.band.flag
  have he : (Fast.Word.one.flip e).interval.Holds (Q.T.eps x.1.1 a) := by
    rw [Fast.Word.flip_ok,Fast.Word.one_ok,opposite_flag hx]
    simpa only [mul_one] using one_ok.flip e
  have hz := z_ok h hg hx
  have hs := (original_ok h hg hx).add ((he.mul h.1).mul hz)
  have ht := hs.mul ((den_ok h a).positive (Q.T.den_low a))
  rw [← div_eq_mul_inv,← Tilt.star] at ht
  have hu := ht.inter (one_ok.sym (Q.T.star_range hx.2.1 a))
  have hr := (Slopes.merged_ok Q.T B.L.ring.C hx.2.1 a Q.P Q.step hu hz
    (ax_ok h a) he (mix_ok h k a)).1
  rw [Shifted.Cell.opposite,TinyNative.Delta.quoteAt,Arch.rat_eq,Fast.Word.a_ok,k.1,k.2.1,
    show B.cell.p.b.k = Native.kind B.L.ring.C from rfl,Native.book_eq,Native.book_eq,
    store_eq,store_eq,Cap.FastCheck.mix_eq]
  simp only [Fast.Word.intersect_ok,Fast.Word.prod_ok,Fast.Word.add_ok,Fast.Word.sub_ok,
    Fast.Word.positive_ok,Fast.Word.one_ok,Fast.Word.sym_ok,Fast.Word.flip_ok,Shifted.den] at hr ⊢
  exact hr

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
