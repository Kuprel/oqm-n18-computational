import N18.Radial.ChartMidRolling
import N18.Radial.ChartTinyDeltaPaired
import N18.Radial.ChartTinyDeltaCached

namespace N18.Radial.TinyNative.Delta

namespace Harbor

open Quick

def askAt (r : Rates) (g : Base) (b : BandData) (x : Fast.Word) (P : Position)
    (e : Bool) : Rat :=
  let q := quoteAt r g b x P.z e
  max 0 (if 0 < P.e.a then q e else if P.e.b < 0 then q (!e)
    else min (q e) (q (!e)))

def north (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : Block :=
  let x := b.shift l u
  let P := project g b.a.lon x
  let z := rat P.z.a
  let e := P.mask D g b l u
  let v := debit D e p z
  let a := askAt r g b x P b.flag
  let c := askAt r g b x P (!b.flag)
  let L := Beam.north l u z (rat P.z.b) (basic g) a c v
  L.block e l u

def pieces (x : Desk) (p : Values) (y : Parcel) :=
  if y.b.north then [north x.nodes x.rates x.frame p y.b y.l y.u]
  else retain x.nodes x.rates x.frame p y.b y.l y.u

@[noinline] def stock (x : Desk) (p : Values) (ts : List Parcel) :=
  (ts.flatMap fun y => pieces x p y).map Quick.pack

def paired (x : Desk) (L R : Cells) (a : Values) (j n : Nat) (z : Values) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := stock x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    Paired.valid x.nodes x.kernel L R a ((Quick.Rolling.retainedClips x j bs).map Quick.Clip.decode) n z

def priced (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Rat) (ss : List Rank.Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := stock x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    Cached.valid x.kernel x.t a ((Quick.Rolling.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Harbor

end N18.Radial.TinyNative.Delta
