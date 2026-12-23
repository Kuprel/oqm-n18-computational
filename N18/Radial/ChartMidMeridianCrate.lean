import N18.Radial.ChartMidMeridianPact

namespace N18.Radial.TinyNative.Delta.Meridian.Crate
open Shifted Quick Fast

def item (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (z : Sprout.Parcel) :=
  let B := z.base
  let P := B.point g
  let d := if B.a then pair.1 else pair.2
  let w := Span.cue r d B.p.b.k P.f (P.e.flip B.a)
  let t := fun _ : Unit =>
    Travel.quote r g pair B.p.b.k (B.original g P) P.z (!B.p.b.flag) (!B.a)
  let c := Travel.fee (Shifted.den g B.a) (w P.z) (Ticks.scaled B.p.l)
    (-Ticks.scaled (-B.p.u)) (B.shift g P).a t
  let cs := Outline.sample (Outline.line H B.p.b.k.straight B.p.b.b) (rat P.z.a) (rat P.z.b)
  Meridian.Basis.fill cs P.angle (Vane.longitude P) c ((2:Int)^z.level)
    (Travel.full P.f P B.p.b.a (encode (B.p.u-B.p.l)))

@[noinline] def book (D : Key → Node) (g : Base) (r : Rates) (zs : List Sprout.Parcel) :=
  zs.map (item (Outline.family D) g r (Forge.sheets r g))

def premium (p : @& Shelf Bill.Line) (z : Pact.Piece) :=
  let r := z.1.price
  let v := match r.caps with
    | [i,j] => Coupon.pair r p i j
    | _ => Bill.due r p
  upDiv (max 0 v) (2^z.2)

def stamp (U : Cells) (zs : List Pact.Piece) (i : Axis) : List Int :=
  if 0 < i.1.val ∧ i.1.val < 9 then
    let p := Bill.ready (Meter.series (U i))
    zs.map (premium p)
  else []

@[noinline] def ledger (U : Cells) (zs : List Pact.Piece) : Pact.Ledger :=
  ⟨zs.map Prod.fst,tabulate (stamp U zs)⟩

end N18.Radial.TinyNative.Delta.Meridian.Crate
