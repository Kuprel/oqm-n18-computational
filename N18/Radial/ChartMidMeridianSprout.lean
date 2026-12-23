import N18.Radial.ChartMidMeridianCoupon
import N18.Radial.ChartMidMeridianSail

namespace N18.Radial.TinyNative.Delta.Meridian.Sprout
open Shifted Quick Fast

structure Parcel where
  base : Cell
  level : Nat

@[noinline] def posted (g : Base) (T : Track) (F : Fence) :=
  let X := ((encode T.k.root).add ((Cap.envelope F.l F.u).flip T.pos)).clamp
  let S := X.normal
  let R := turn g T.a
  (Surf.ring F.n).filterMap fun a =>
    let B : Cell := ⟨⟨⟨T.k,T.b,T.pos,a⟩,F.l,F.u⟩,T.e,T.a⟩
    let P := Span.bend R T.e X S a.lon
    if B.possible g P T.width then some (Parcel.mk B F.n) else none

@[noinline] def parcels (g : Base) (ts : List Track) :=
  ts.flatMap fun T => T.spans.flatMap (posted g T)

def reduce (p : Coupon.Data) (xs : List Parcel) (bs : List Meter.Bucket) :=
  (xs.zip bs).filterMap fun z =>
    if Coupon.width p z.2 = 0 then none else some z.1

@[noinline] def stock (g : Base) (ts : List Track) (p : Axis → Rat) (bs : List Meter.Bucket) :=
  reduce (Coupon.ready (Meter.series p)) (parcels g ts) bs

def item (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (z : Parcel) :=
  let B := z.base
  let P := B.point g
  let d := if B.a then pair.1 else pair.2
  let w := Span.cue r d B.p.b.k P.f (P.e.flip B.a)
  let A : Panel := ⟨Span.pane H B.p.b P,B.p.u,1/2^z.level,Span.charge g r pair w B P⟩
  Table.fill ⟨A,moments P B.p.b.a Word.one (B.p.u-B.p.l)⟩

@[noinline] def book (D : Key → Node) (g : Base) (r : Rates) (zs : List Parcel) :=
  zs.map (item (Outline.family D) g r (Forge.sheets r g))

end N18.Radial.TinyNative.Delta.Meridian.Sprout
