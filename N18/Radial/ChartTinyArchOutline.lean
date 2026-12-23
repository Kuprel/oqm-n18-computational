import N18.Radial.ChartMidOutlineProof
import N18.Radial.ChartTinyArchFlagsRows
import N18.Radial.ChartTinyDeltaSail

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
theorem sail_trim (v : Values) (bs : List Block) :
    Sail.trim v bs = bs.map (Reserve.adjust v) := by
  have e : Sail.adjust (Ticks.table v) v = Reserve.adjust v := by
    funext b
    simp only [Sail.adjust,Reserve.adjust,Ticks.upper_eq]
  simp only [Sail.trim,e]

theorem sail_steps (U : Cells) (a : Values) (bs : List Block) (n : ℕ) (w : Values) :
    Sail.steps U a bs n w = Reserve.steps U a bs n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [Sail.steps,Reserve.steps,assigned_eq,awards_eq,ih]

theorem sail_check (x : Desk) (a : Values) (j n : ℕ) (z : Values)
    (b : ℚ) (ss : List Rank.Segment) :
    Sail.check x a j n z b ss = Flags.check x a j n z b ss := by
  simp only [Sail.check,Flags.check,Outline.stockFor_eq,harbor_stock,
    Sail.valid,Flags.valid,sail_trim,sail_steps]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
