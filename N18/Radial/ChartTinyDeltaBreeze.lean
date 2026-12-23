import N18.Radial.ChartTinyDeltaWind

namespace N18.Radial.TinyNative.Delta


namespace Breeze
open Quick Directed

def roof (y : Fast.Word) (a b : Rat) :=
  let x := if a ≤ b then min y.a y.b else max y.a y.b
  ((a+b)+rat x*(a-b))/2

def direct (q : Weights) (v : Row Rat) :=
  let x := Ticks.scaled q.low
  let y := Ticks.scaled q.high
  if Ticks.exactAt q.low x && Ticks.exactAt q.high y then
    (Ticks.column v).top x y else q.price v

def charge (p : Pair) (q : Weights) (y : Fast.Word) (i : Key) :=
  let a := p.pos.get i
  let b := p.neg.get i
  let w := Vector.ofFn fun j => roof y (a.get j) (b.get j)
  direct q w

def debit (D : Key → Node) (e : Envelope) (p : Pair) (y : Fast.Word) (l : Rat) :=
  let ys := e.caps.map fun u => (u.1,u.2,charge p e.weights y u.1)
  let r := (ys.map fun u =>
    let k := (D u.1).m
    if 0 < k then u.2.2 / k else 0).foldr max 0
  if 0 < l then min r (max 0 (Envelope.bound (ys.map fun u => u.2) / l)) else r

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Pair)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (b : BandData) (l u : Rat) : List Block :=
  let x := b.shift l u
  let P := project g b.a.lon x
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := debit D e p (Vane.longitude P) z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (Forge.toll r g pair b x P b.flag) (Forge.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := Forge.ridge g b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then Outline.mask F g b l u P
        else Outline.mask F g b f u (sweepAt g b f u)
      [(L.times (Forge.toll r g pair b x P b.flag)).block e f u]
    else []

@[noinline] def stock (x : Desk) (p : Pair) (ts : List Parcel) :=
  let F := Outline.family x.nodes
  let s := Forge.sheets x.rates x.frame
  (ts.flatMap fun y => retain x.nodes x.rates x.frame p s F y.b y.l y.u).map Outline.pack

def check (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let p := (prepay x ts).active (contract d.kernel a)
  let bs := stock d p ts
  Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Midpoint.Fast.valid d.kernel d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

end Breeze
end N18.Radial.TinyNative.Delta
