import N18.Radial.ChartLatitudeMeridianMintRun

namespace N18.Radial.TinyNative.Delta.Meridian.Lantern
open Shifted

abbrev Tariff := Axis → Rat

def global (ws : List Tariff) (i : Axis) := ws.foldr (fun w x => max (w i) x) 0

def tail (bank : Mint.Board) (l r : Rat) (w : Tariff) (s : Tally.State) : Nat → Tally.State
  | 0 => s
  | n+1 => FastMint.tick bank l r w (tail bank l r w s n)

def plain (bank : Mint.Board) (l r : Rat) (w : Tariff) (s : Route.State) : Nat → Route.State
  | 0 => s
  | n+1 => PlainMint.step bank l r w (plain bank l r w s n)

@[noinline] def test (bank : Mint.Board) (U : Cells) (l r : Rat)
    (s : Tally.State) (k : Nat) (w : Tariff) :=
  let v := (tabulate w).get
  Tally.finish U l r v (tail bank l r v s k)

/-- Use a common upper tariff for the first rounds, then specialize
the remaining active cells to each of the smaller tariffs. -/
@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (ws : List Tariff) (n k : Nat) :=
  let bank := Mint.board t U
  let s := FastMint.loop bank c b (tabulate (global ws)).get n
  ws.all (test bank U b.left b.right s k)

def check (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (ws : List Tariff) (n k : Nat) (w : Tariff) :=
  let bank := Mint.board t U
  let s := PlainMint.loop bank c b (global ws) n
  Route.finish U b.left b.right w (plain bank b.left b.right w s k)

end N18.Radial.TinyNative.Delta.Meridian.Lantern
