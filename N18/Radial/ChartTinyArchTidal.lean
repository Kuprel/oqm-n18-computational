import N18.Radial.ChartMidFeesProof
import N18.Radial.ChartTinyArchReuse
import N18.Radial.ChartTinyDeltaTide
import N18.Radial.ChartTinyArchSweepEq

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
open TinyNative.Delta.Tide
set_option maxHeartbeats 100000

theorem tide_rate (l h v : ℤ) (e : Curve.Data) :
    Tide.rate l h v (Tide.convert e) = Curve.rate l h v e := by
  simp only [Tide.rate,Curve.rate,Tide.convert,Column.amount_eq]
  rfl
theorem tide_marks_eq (v : TinyNative.Vec) (M : Rank.Model) (w a : Values) (es : Shelf Curve.Data)
    (l : ℤ) (s : Rank.Segment) :
    Tide.marks v M w a (Tide.guides es) l s = TinyNative.Delta.Bound.marks v M w a es l s := by
  have h : Tide.raw v M.u (Tide.guides es) l s = Curve.marks v M.u es l s := by
    refine shelf_eq _ _ (fun i => ?_)
    simp only [Tide.raw,Curve.marks,Tide.guides,entry_create,entry_face,tide_rate]
  simp only [Tide.marks,TinyNative.Delta.Bound.marks,h]

theorem tide_covers_eq (v : TinyNative.Vec) (M : Rank.Model) (w a : Values) (es : Shelf Curve.Data)
    (l : ℤ) (ss : List Rank.Segment) :
    Tide.covers v M w a (Tide.guides es) l ss = TinyNative.Delta.Bound.covers v M w a es l ss := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih =>
    simp only [Tide.covers,TinyNative.Delta.Bound.covers,Tide.passed,
      TinyNative.Delta.Bound.passed,tide_marks_eq,ih]

theorem tide_certify_eq (U : Cells) (v : TinyNative.Vec) (M : Rank.Model) (w a : Values)
    (es : Shelf Curve.Data) (ss : List Rank.Segment) :
    Tide.certify U v M w a es ss = TinyNative.Delta.Bound.certify U v M w a es ss := by
  simp only [Tide.certify,TinyNative.Delta.Bound.certify,tide_covers_eq]


theorem tide_valid (U : Cells) (v : TinyNative.Vec) (a : Values) (bs : List Block) (n : ℕ)
    (z : Values) (b : ℚ) (ss : List Rank.Segment) :
    Tide.valid U v a bs n z b ss = Sail.valid U v a bs n z b ss := by
  simp only [Tide.valid,Sail.valid,Tide.ready,Flags.ready,tide_certify_eq,fast_certify_eq,reuse_tables]

theorem tide_check (x : Desk) (a : Values) (j n : ℕ) (z : Values)
    (b : ℚ) (ss : List Rank.Segment) :
    Tide.check x a j n z b ss = Sail.check x a j n z b ss := by
  simp only [Tide.check,Sail.check,Fees.chargeFor_eq,tide_valid]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
