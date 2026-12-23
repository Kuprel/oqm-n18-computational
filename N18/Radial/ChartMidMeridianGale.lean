import N18.Radial.ChartMidMeridianBrisk

namespace N18.Radial.TinyNative.Delta.Meridian.Gale
open Shifted Quick Fast Brisk

def prepare (s : Pact.Ledger) := s.cells.map fun b => tagged ⟨b,0⟩

@[noinline] def widths (zs : List Slip) (p : Axis → Rat) :=
  zs.map (size (Coupon.ready (Meter.series p)))

def dot (s : Mint.Sheet) (v : Mint.Lot) (i : Axis) :=
  let a := s.a.get i
  let q := Mint.addUp fun j =>
    if j.1.val < 9 then a.get j * v.v.get j else 0
  (q : Rat) / ((s.d : Rat) * v.n)

def direct (b : Mint.Sheet) (s : Pact.Ledger) (w : List Int) (v : Mint.Lot)
    (p : Axis → Rat) (i : Axis) :=
  if 0 < i.1.val ∧ i.1.val < 9 then
    let x := dot b v i
    let y := Meter.decode (Pact.expenses (s.premiums.get i) w 0)
    min (p i) (x + y)
  else p i

@[noinline] def prices (bank : Mint.Board) (s : Pact.Ledger) (zs : List Slip)
    (u m p : Axis → Rat) :=
  let ws := widths zs u
  let q := Mint.funds m
  tabulate (direct bank.base s ws q p)

@[noinline] def tick (bank : Mint.Board) (z : Pact.Ledger) (zs : List Slip)
    (l r : Rat) (w : Axis → Rat) (s : State) : State :=
  let m := s.bound.get
  let p := Mint.quote bank m
  let a := paid s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := prices bank z zs p.get u.get (Mint.quote bank u.get).get
  let q := Locker.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (q.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),q.2,a.2⟩

def loop (bank : Mint.Board) (z : Pact.Ledger) (zs : List Slip)
    (l r : Rat) (w : Axis → Rat) (s : State) : Nat → State × Bool
  | 0 => (s,false)
  | n+1 =>
    let a := loop bank z zs l r w s n
    if a.2 then a else
      let b := tick bank z zs l r w a.1
      (b,stable a.1 b)

@[noinline] def run (U : Cells) (bank : Mint.Board) (z : Pact.Ledger)
    (l r : Rat) (w : Axis → Rat) (s : Tally.State) (n : Nat) :=
  Tally.finish U l r w (Brisk.exit (loop bank z (prepare z) l r w (enter s) n).1)

end N18.Radial.TinyNative.Delta.Meridian.Gale
