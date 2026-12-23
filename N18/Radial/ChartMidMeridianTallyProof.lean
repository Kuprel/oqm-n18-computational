import N18.Radial.ChartMidMeridianTally
import N18.Radial.ChartMidMeridianLockerProof

namespace N18.Radial.TinyNative.Delta.Meridian.Tally
open Shifted

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

def view (s : State) : Route.State :=
  ⟨s.bound,Locker.cells s.main,Recall.parcels s.aside⟩

def Valid (s : State) := Locker.Valid s.main ∧ Recall.valid s.aside

theorem tick_ok (t : Vec) (U : Cells) (l r : ℚ)
    (w : Axis → ℚ) (s : State) (h : Valid s) :
    Valid (tick t U l r w s) ∧
    view (tick t U l r w s) = Route.step t U l r w (view s) := by
  let m := s.bound.get
  let p := (Vault.quotes t U m).get
  let a := Recall.step s.aside p
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let y := Balance.pair (Vault.quotes t U u.get).get w l r
  refine ⟨⟨Locker.valid_step y h.1,Recall.valid_step h.2 p⟩,?_⟩
  have round (q : Balance.Pair) := Locker.step_eq q h.1
  simp only [tick,view,Route.step,← Recall.step_eq h.2 p,← round,p,m]

theorem loop_ok (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) :
    Valid (loop t c U b w n) ∧
    view (loop t c U b w n) = Route.loop t c U b w n := by
  induction n with
  | zero =>
    refine ⟨⟨Locker.valid_start b.main,Recall.valid_start b.aside⟩,?_⟩
    simp only [loop,Route.loop,Route.start,view,Locker.cells_start,Recall.parcels_start]
  | succ n ih =>
    rw [loop,Route.loop,← ih.2]
    exact tick_ok t U b.left b.right w _ ih.1

theorem accept_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : accept t c U b w n = Route.accept t c U b w n := by
  rw [accept,Route.accept,← (loop_ok t c U b w n).2]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Tally
