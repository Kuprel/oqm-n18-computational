import N18.Radial.ChartLatitudeMeridianSprint
import N18.Radial.ChartLatitudeMeridianWaveProof

namespace N18.Radial.TinyNative.Delta.Meridian.Sprint
open Shifted

theorem step_eq (t : Vec) (U : Cells) (l r : ℚ)
    (w : Axis → ℚ) (s : Route.State) :
    step t U l r w s = Route.step t U l r w s := by
  simp only [step,Route.step,Bill.step_eq,Wave.step_eq]

theorem loop_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : loop t c U b w n = Route.loop t c U b w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,Route.loop,ih,step_eq]

theorem accept_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : accept t c U b w n = Route.accept t c U b w n := by
  simp only [accept,Route.accept,loop_eq]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Sprint
