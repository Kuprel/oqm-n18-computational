import N18.Radial.ChartMidMeridianBriskProof

namespace N18.Radial.TinyNative.Delta.Meridian.Brisk
open Shifted Quick Fast

set_option maxRecDepth 8192
set_option maxHeartbeats 265000

theorem tick_eq (bank : Mint.Board) (l r : ℚ) (w : Axis → ℚ) (s : State) :
    exit (tick bank l r w s) = FastMint.tick bank l r w (exit s) := by
  simp only [tick,FastMint.tick,exit,← paid_eq]

theorem stable_eq (s t : State) :
    Conifer.stable (exit s) (exit t) = stable s t := rfl

theorem loop_eq (bank : Mint.Board) (l r : ℚ) (w : Axis → ℚ) (s : State) (n : ℕ) :
    Conifer.advance bank l r w (exit s) n =
      (exit (loop bank l r w s n).1,(loop bank l r w s n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Conifer.advance,ih,loop]
    dsimp only
    split
    · rfl
    rw [← tick_eq,stable_eq]

theorem run_eq (bank : Mint.Board) (l r : ℚ) (w : Axis → ℚ) (s : Tally.State) (n : ℕ) :
    run bank l r w s n = (Conifer.advance bank l r w s n).1 := by
  have h := loop_eq bank l r w (enter s) n
  have e : exit (enter s) = s := by simp only [enter,exit,read_start]
  rw [e] at h
  rw [run,h]

end N18.Radial.TinyNative.Delta.Meridian.Brisk
