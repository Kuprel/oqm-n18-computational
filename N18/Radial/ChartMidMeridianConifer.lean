import N18.Radial.ChartMidMeridianLantern

namespace N18.Radial.TinyNative.Delta.Meridian.Conifer
open Lantern

def stable (x y : Tally.State) := Current.axes.all fun i => x.bound.get i == y.bound.get i

def advance (bank : Mint.Board) (l r : Rat) (w : Tariff)
    (s : Tally.State) : Nat → Tally.State × Bool
  | 0 => (s,false)
  | n+1 =>
    let a := advance bank l r w s n
    if a.2 then a else
      let b := FastMint.tick bank l r w a.1
      (b,stable a.1 b)

@[noinline] def apply (bank : Mint.Board) (l r : Rat)
    (ws : List Tariff) (s : Tally.State) (n : Nat) :=
  (advance bank l r (tabulate (global ws)).get s n).1

/-- The head of the schedule is the number of common rounds.
The remainder applies recursively to each half of the tariff list. -/
def run (bank : Mint.Board) (U : Cells) (l r : Rat) :
    List Nat → Tally.State → List Tariff → Bool
  | [], s, ws => Tally.finish U l r (tabulate (global ws)).get s
  | n :: ns, s, ws =>
    let q := apply bank l r ws s n
    if ns.isEmpty || ws.length ≤ 1 then run bank U l r ns q ws else
      let split := ws.length/2
      run bank U l r ns q (ws.take split) && run bank U l r ns q (ws.drop split)

@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (ws : List Tariff) (ns : List Nat) :=
  let bank := Mint.board t U
  let s := FastMint.loop bank c b (fun _ => 0) 0
  run bank U b.left b.right ns s ws

end N18.Radial.TinyNative.Delta.Meridian.Conifer
