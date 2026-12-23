import N18.Radial.ChartTinyArchTidalRows
import N18.Radial.ChartTinyDeltaOffset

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

theorem offset_ready (U : Cells) (v : TinyNative.Vec) (a : Values) (bs : List Block) (w : Values)
    (b : Values) (ss : List Rank.Segment) :
    Offset.Fast.ready U v a bs w b ss = Offset.ready U v a bs w b ss := by
  simp only [Offset.Fast.ready,Offset.ready,assigned_eq,awards_eq,reuse_tables,
    ledgers_eq,tide_certify_eq]

theorem offset_check (x : Desk) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    Offset.Fast.check x a j n z b ss = Offset.check x a j n z b ss := by
  simp only [Offset.Fast.check,Offset.check,Fees.chargeFor_eq,Outline.stockFor_eq,
    Incremental.retainedClips_eq,Offset.Fast.valid,Offset.valid,sail_trim,sail_steps,offset_ready]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
