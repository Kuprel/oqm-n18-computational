import N18.Radial.ChartMidMeridianGaleDot

namespace N18.Radial.TinyNative.Delta.Meridian.Gale
open Shifted Quick Fast Brisk

set_option maxRecDepth 8192
set_option maxHeartbeats 370000

theorem tick_eq (t : Vec) (U : Cells) (z : Pact.Ledger) (l r : ℚ) (w : Axis → ℚ) (s : State) :
    Brisk.exit (tick (Mint.board t U) z (prepare z) l r w s) =
      Pact.tick U (Mint.board t U) z l r w (Brisk.exit s) := by
  simp only [tick,Pact.tick,Brisk.exit,prices_eq,← paid_eq]

theorem loop_eq (t : Vec) (U : Cells) (z : Pact.Ledger) (l r : ℚ) (w : Axis → ℚ)
    (s : State) (n : ℕ) :
    let b := Mint.board t U
    Pact.advance U b z l r w (Brisk.exit s) n =
      (Brisk.exit (loop b z (prepare z) l r w s n).1,(loop b z (prepare z) l r w s n).2) := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Pact.advance,ih,loop]
    dsimp only
    split
    · rfl
    rw [← tick_eq,Brisk.stable_eq]

theorem run_eq (t : Vec) (U : Cells) (z : Pact.Ledger) (l r : ℚ) (w : Axis → ℚ)
    (s : Tally.State) (n : ℕ) :
    run U (Mint.board t U) z l r (tabulate (Lantern.global [w])).get s n =
      Pact.run U (Mint.board t U) z l r w s n := by
  have h := loop_eq t U z l r (tabulate (Lantern.global [w])).get (enter s) n
  dsimp only at h
  have e : Brisk.exit (enter s) = s := by simp only [enter,Brisk.exit,read_start]
  rw [e] at h
  simp only [run,Pact.run,h]

end N18.Radial.TinyNative.Delta.Meridian.Gale
