import N18.Radial.ChartTinyDeltaPort

namespace N18.Radial.TinyNative.Delta

namespace Pier
open Directed Quick

structure Coin where
  cap : Rat
  height : Rat
  quote : Rat

def radial (ys : List Coin) :=
  (ys.map fun u => if 0 < u.height then u.quote / u.height else 0).foldr max 0

def low (ys : List Coin) :=
  (ys.map fun u => if 0 < u.height then u.quote / u.height else 1).foldr min 1

def slope (ys : List Coin) (l : Rat) :=
  let r := radial ys
  if 0 < l then
    let s := low ys
    let a := Envelope.bound (ys.map fun u => (u.cap,u.quote-s*u.height))
    min r (s + max 0 (a/l))
  else r

def debit (D : Key → Node) (e : Envelope) (p : Pair) (v : Inlet.Ledger) (y : Fast.Word) (l : Rat) :=
  slope (e.caps.map fun u => Coin.mk u.2 (D u.1).m (Inlet.charge p v e.weights y u.1)) l

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (R : Inlet.Ledger)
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
  let R := Inlet.ledger p
  ts.map fun t => Cache.mk (Cloud.fixed s t) (retain d.nodes d.rates d.frame p R b F t)

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Sky.board d.frame ts
  let U := (Foam.board s d.nodes x.raw d.kernel).read
  let p := (Port.front x bs).funded (contract U a)
  let rs := rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Bounds.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Pier
end N18.Radial.TinyNative.Delta
