import N18.Radial.ChartMidMeridianRecallLoop
import N18.Radial.ChartMidMeridianRecallProof
import N18.Radial.ChartLatitudeMeridianSprintProof

namespace N18.Radial.TinyNative.Delta.Meridian.Recall
open Shifted

def view (s : State) : Route.State := ⟨s.bound,s.main,parcels s.aside⟩

theorem tick_ok (t : Vec) (U : Cells) (l r : ℚ)
    (w : Axis → ℚ) (s : State) (h : valid s.aside) :
    valid (tick t U l r w s).aside ∧
    view (tick t U l r w s) = Route.step t U l r w (view s) := by
  let p := (Vault.quotes t U s.bound.get).get
  refine ⟨valid_step h p,?_⟩
  simp only [tick,view,Route.step,← step_eq h p,Wave.step_eq,p]

theorem loop_ok (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) :
    valid (loop t c U b w n).aside ∧
    view (loop t c U b w n) = Route.loop t c U b w n := by
  induction n with
  | zero =>
    refine ⟨valid_start b.aside,?_⟩
    simp only [loop,Route.loop,Route.start,view,parcels_start]
  | succ n ih =>
    rw [loop,Route.loop,← ih.2]
    exact tick_ok t U b.left b.right w _ ih.1

theorem accept_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : accept t c U b w n = Route.accept t c U b w n := by
  rw [accept,Route.accept,← (loop_ok t c U b w n).2]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Recall
