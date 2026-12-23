import N18.Radial.ChartLatitudeMeridianMintRun
import N18.Radial.ChartMidMeridianTallyProof

namespace N18.Radial.TinyNative.Delta.Meridian.FastMint
open Tally Shifted
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem tick_ok (bank : Mint.Board) (l r : ℚ)
    (w : Axis → ℚ) (s : State) (h : Valid s) :
    Valid (tick bank l r w s) ∧
    view (tick bank l r w s) = PlainMint.step bank l r w (view s) := by
  let m := s.bound.get
  let p := (Mint.quote bank m).get
  let a := Recall.step s.aside p
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let y := Balance.pair (Mint.quote bank u.get).get w l r
  refine ⟨⟨Locker.valid_step y h.1,Recall.valid_step h.2 p⟩,?_⟩
  have round (q : Balance.Pair) := Locker.step_eq q h.1
  simp only [tick,view,PlainMint.step,← Recall.step_eq h.2 p,← round,p,m]

theorem loop_ok (bank : Mint.Board) (c : Vec) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) :
    Valid (loop bank c b w n) ∧
    view (loop bank c b w n) = PlainMint.loop bank c b w n := by
  induction n with
  | zero =>
    refine ⟨⟨Locker.valid_start b.main,Recall.valid_start b.aside⟩,?_⟩
    simp only [loop,PlainMint.loop,Route.start,view,Locker.cells_start,Recall.parcels_start]
  | succ n ih =>
    rw [loop,PlainMint.loop,← ih.2]
    exact tick_ok bank b.left b.right w _ ih.1

theorem accept_eq (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → ℚ) (n : ℕ) : accept t c U b w n = PlainMint.accept t c U b w n := by
  rw [accept,PlainMint.accept,← (loop_ok (Mint.board t U) c b w n).2]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.FastMint
