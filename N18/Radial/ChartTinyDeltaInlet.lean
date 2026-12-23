import N18.Radial.ChartTinyDeltaCloud

namespace N18.Radial.TinyNative.Delta

namespace Inlet
open Directed Quick

structure Ledger where
  d : Nat
  pos : Shelf Int
  neg : Shelf Int

def denoms (p : Pair) := Current.axes.flatMap fun i => [entry p.pos i, entry p.neg i]

@[noinline] def ledger (p : Pair) : Ledger :=
  let d := Current.common (denoms p)
  ⟨d,create fun i => Current.put d (entry p.pos i),
    create fun i => Current.put d (entry p.neg i)⟩

def roofAt (v : Ledger) (z : Fast.Word) (i : Key) : Row Int :=
  Vector.ofFn fun j => Current.roof z ((v.pos.get i).get j) ((v.neg.get i).get j)

def charge (p : Pair) (v : Ledger) (q : Weights) (y : Fast.Word) (i : Key) :=
  let a := Ticks.scaled q.low
  let b := Ticks.scaled q.high
  if Ticks.exactAt q.low a && Ticks.exactAt q.high b then
    Ticks.decode (Current.unit v.d) (price a b (roofAt v y i))
  else Breeze.charge p q y i

def debit (D : Key → Node) (e : Envelope) (p : Pair) (v : Ledger) (y : Fast.Word) (l : Rat) :=
  let ys := e.caps.map fun u => (u.1,u.2,charge p v e.weights y u.1)
  let r := (ys.map fun u =>
    let k := (D u.1).m
    if 0 < k then u.2.2 / k else 0).foldr max 0
  if 0 < l then min r (max 0 (Envelope.bound (ys.map fun u => u.2) / l)) else r

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (R : Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := debit D e p R (Vane.longitude P) z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (Forge.toll r g pair b x P b.flag) (Forge.toll r g pair b x P (!b.flag)) v
    [Sky.slim g b P l u (L.block e l u)]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f u
      let e := Outline.mask F g b f u R
      [Sky.slim g b R f u ((t.L.times (Forge.toll r g pair b x P b.flag)).block e f u)]
    else []


open Cloud

@[noinline] def rows (s : Rat) (d : Desk) (p : Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := ledger p
  ts.map fun t => Cache.mk (Cloud.fixed s t) (retain d.nodes d.rates d.frame p R b F t)

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Sky.board d.frame ts
  let U := (Foam.board s d.nodes x.raw d.kernel).read
  let p := (Sky.prepare x bs).funded (contract U a)
  let rs := rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Incremental.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Inlet
end N18.Radial.TinyNative.Delta
