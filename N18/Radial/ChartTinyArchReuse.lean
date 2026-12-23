import N18.Radial.ChartTinyDeltaReuse
import N18.Radial.ChartTinyArchOutlineRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem reuse_initial (w t c : ℤ) (es : List Event) (d : ℤ) :
    Reuse.initial (Rank.ledger w t c es 0 d 0 0) es = Curve.headCost w t c es d := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.p = 0
    · simp only [Reuse.initial,Curve.headCost,h,if_true,Rank.ledger,
        sub_zero,Int.mul_zero,Int.add_zero,
        List.drop_succ_cons,List.drop_zero,ih]
    rw [Reuse.initial,if_neg h,Curve.headCost,if_neg h]
    simp only [Rank.ledger,sub_zero,Int.zero_add,Int.add_zero,List.drop_succ_cons,List.drop_zero]
    rfl

theorem reuse_packet (w d c : ℚ) (js : List Event) (v : ℤ) :
    Reuse.packet w d c js v = Cached.packet w d c js v := by
  simp only [Reuse.packet,Cached.packet,reuse_initial]

theorem reuse_tables (e : Cached.Bookings) (f : Shelf ℤ) (w D c : Values) :
    Reuse.tables e f w D c = Cached.tables e f w D c := by
  refine shelf_eq _ _ (fun i => ?_)
  simp only [Reuse.tables,Cached.tables,entry_create,reuse_packet]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
