import N18.Radial.ChartMidMeridianCaravan
import N18.Radial.ChartMidMeridianSpanProof
import N18.Radial.ChartMidMeridianBillProof

namespace N18.Radial.TinyNative.Delta.Meridian.Caravan
open Shifted

theorem build_eq (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence) (ts : List Track) :
    build D g r ss ts = Journal.build D g r ss ts := by
  simp only [build,Span.book_eq,Journal.build]

theorem step_eq (t : Vec) (U : Cells) (l r : ℚ)
    (w : Axis → ℚ) (s : Route.State) :
    step t U l r w s = Route.step t U l r w s := by
  simp only [step,Route.step,Bill.step_eq]

theorem loop_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : loop t c U b w n = Route.loop t c U b w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,Route.loop,ih,step_eq]

theorem accept_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : accept t c U b w n = Route.accept t c U b w n := by
  simp only [accept,Route.accept,loop_eq]

end N18.Radial.TinyNative.Delta.Meridian.Caravan
