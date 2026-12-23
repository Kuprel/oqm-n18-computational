import N18.Radial.ChartTinyArchCenterPrice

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
open TinyNative.Delta.Midpoint

theorem center_passed (v : TinyNative.Vec) (m : Rank.Model) (w a : Values) (es : Shelf Curve.Data)
    (l : ℤ) (s : Rank.Segment) :
    Midpoint.Fast.passed v m w a (Tide.guides es) l s = Midpoint.passed v m w a es l s := by
  by_cases h : 0 < l ∧ 0 < s.high
  · simp only [Midpoint.Fast.passed,Midpoint.passed,if_pos h,decide_eq_true h,if_true,
      Bool.not_true,Bool.false_or,tide_marks_eq,TinyNative.Delta.Bound.passed]
  simp only [Midpoint.Fast.passed,Midpoint.passed,if_neg h,decide_eq_false h,Bool.false_eq_true,
    if_false,Bool.not_false,Bool.true_or,Bool.and_true,tide_marks_eq,TinyNative.Delta.Bound.passed]

theorem center_covers (v : TinyNative.Vec) (m : Rank.Model) (w a : Values) (es : Shelf Curve.Data)
    (l : ℤ) (ss : List Rank.Segment) :
    Midpoint.Fast.covers v m w a (Tide.guides es) l ss = Midpoint.covers v m w a es l ss := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih =>
    simp only [Midpoint.Fast.covers,Midpoint.covers,center_passed,ih]

theorem center_certify (U : Cells) (v : TinyNative.Vec) (m : Rank.Model) (w a : Values)
    (es : Shelf Curve.Data) (ss : List Rank.Segment) :
    Midpoint.Fast.certify U v m w a es ss = Midpoint.certify U v m w a es ss := by
  simp only [Midpoint.Fast.certify,Midpoint.certify,center_covers]

theorem center_ready (U : Cells) (v : TinyNative.Vec) (a : Values) (bs : List Block) (w : Values)
    (b : Values) (ss : List Rank.Segment) :
    Midpoint.Fast.ready U v a bs w b ss = Midpoint.ready U v a bs w b ss := by
  simp only [Midpoint.Fast.ready,Midpoint.ready,assigned_eq,awards_eq,reuse_tables,
    ledgers_eq,center_certify]

theorem center_check (x : Desk) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    Midpoint.Fast.check x a j n z b ss = Midpoint.check x a j n z b ss := by
  simp only [Midpoint.Fast.check,Midpoint.check,Fees.chargeFor_eq,Outline.stockFor_eq,
    Incremental.retainedClips_eq,Midpoint.Fast.valid,Midpoint.valid,sail_trim,sail_steps,center_ready]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
