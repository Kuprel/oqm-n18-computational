import N18.Radial.ChartMidMeridianGate

namespace N18.Radial.TinyNative.Delta.Meridian.Locker
open Shifted Quick

structure Note where
  cell : Balance.Cell
  stamp : Option Gate.Stamp
  full : Bool

structure Ledger where
  fixed : Meter.Grid
  kept : List Note

structure Work where
  saved : Ledger
  extra : Meter.Grid

def empty : Meter.Grid := ⟨Quick.empty,Quick.empty⟩

def debit (p : Vane.Pane) (q : Row Rat) (v : Meter.Grid) (k : Key × Rat) : Meter.Grid :=
  let h := Envelope.height p.e.caps k.1
  let side := fun b =>
    let c := max 0 (h * Shifted.side p.y b)
    Vector.ofFn fun j : Fin 3 => max 0 (Table.ceilPair c (q.get j))
  ⟨pay v.pos (side true) (k.1,-1),pay v.neg (side false) (k.1,-1)⟩

def remove (v : Meter.Grid) (z : Balance.Cell) : Meter.Grid :=
  let A := z.info
  let P := A.band.P
  P.e.caps.foldl (debit P (Dock.reduced A A.band.high)) v

def loose (z : Note) (v : Meter.Grid) :=
  if z.full then remove v z.cell else v

def fill (z : Note) (v : Meter.Grid) :=
  if z.full then v else Wave.post v (z.cell,z.cell.info.band.high)

def update (a : Gate.Cost) (u : Work) (z : Note) : Work :=
  let x := Gate.ceiling a z.cell z.stamp
  let v := u.saved.fixed
  let ks := u.saved.kept
  if Front.active (z.cell,x) then
    if x = z.cell.info.band.high then
      ⟨⟨fill z v,{z with full:=true} :: ks⟩,u.extra⟩
    else
      ⟨⟨loose z v,{z with full:=false} :: ks⟩,Wave.post u.extra (z.cell,x)⟩
  else
    ⟨⟨loose z v,ks⟩,u.extra⟩

@[noinline] def start (zs : List Balance.Cell) : Ledger :=
  ⟨empty,zs.map fun z => ⟨z,Gate.reserve z,false⟩⟩

@[noinline] def advance (a : Balance.Pair) (s : Ledger) :=
  s.kept.foldl (update (Gate.ready a)) ⟨⟨s.fixed,[]⟩,empty⟩

@[noinline] def step (a : Balance.Pair) (s : Ledger) :=
  let u := advance a s
  let y := tabulate fun i => rat (u.saved.fixed.get i + u.extra.get i)
  (y,Ledger.mk u.saved.fixed u.saved.kept.reverse)

end N18.Radial.TinyNative.Delta.Meridian.Locker
