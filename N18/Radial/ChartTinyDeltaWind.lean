import N18.Radial.ChartTinyDeltaRetain

namespace N18.Radial.TinyNative.Delta


namespace Directed

structure Wind where
  raw : Cells
  full : Cells
  desk : Desk

def Wind.withRow (x : Wind) (g : Base) (gs : List Corridor) : Wind :=
  { x with desk := { x.desk with frame := g, lanes := gs } }

@[noinline] def rawClip (U V : Cells) (l u : Rat) :=
  tabulate fun i => tabulate fun j => Cap.peak U V l u i j

@[noinline] def raw (D : Key → Node) (bot top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := matrixCache (bot.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  rawClip m.read n.read l u

@[noinline] def wind (D : Key → Node) (bot top : List Entry)
    (l u : Rat) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Wind :=
  let d := stash D
  let m := matrixCache (bot.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  let a := rawClip m.read n.read l u
  let b := Cap.clip m.read n.read l u
  let e := Orbit.clip m.read n.read l u
  ⟨a.read,b.read,⟨d.val,e.read,(stash t).val,(stash c).val,g,r,gs⟩⟩

@[noinline] def prepay (x : Wind) (ts : List Parcel) :=
  let d := x.desk
  let u := Quick.Fees.chargeFor { d with kernel := x.full } ts
  let ps := Vane.panels d.nodes d.frame ts
  prepare x.raw u ps

@[noinline] def stock (x : Desk) (p : Pair) (ts : List Parcel) :=
  (ts.flatMap fun y => retainAt x.nodes x.rates x.frame p y.b y.l y.u).map Quick.pack

def check (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let p := (prepay x ts).active (contract d.kernel a)
  let bs := stock d p ts
  Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Midpoint.Fast.valid d.kernel d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

end Directed
end N18.Radial.TinyNative.Delta
