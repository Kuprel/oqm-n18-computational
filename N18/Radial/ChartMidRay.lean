import N18.Radial.ChartMidStripe

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Ray
open Stations (Rules)
open Orbit (Aim faces tickets fits check)

def take (r : Rules) (U : Aim) (x y : Stations.Band) (R : Four Role) : Four Matrix9 :=
  if fits x y 2048 then Stripe.tables U.a U.b x.k2.get y.k2.get r.n2.mass R else
  if fits x y 256 then Stripe.tables U.a U.b x.k3.get y.k3.get r.n3.mass R else
  if fits x y 64 then Stripe.tables U.a U.b x.k4.get y.k4.get r.n4.mass R else
  if fits x y 32 then Stripe.tables U.a U.b x.k5.get y.k5.get r.n5.mass R else
    Stripe.tables U.a U.b x.k7.get y.k7.get r.n7.mass R

def joined (r : Rules) (J : Four Interval) (U : Aim) (x y : Stations.Band) :=
  let c := at4 (faces U x y)
  let t := take r U x y (tickets J c)
  let f := Sector.fields U.field x.edge y.edge
  save4 fun p =>
    let h := Sector.settle U.field x.edge f p (c p)
    Summary.mk (at4 t p) h.lo h.hi

def fold (r : Rules) (J : Four Interval) (U : Aim) : Nat → Stations.Tree → Stations.Tree → Four Summary
  | 0,x,y => joined r J U x.root y.root
  | n+1,x,y =>
    if Sector.tests U.a.axis U.b.axis x.root.edge y.root.edge then
      Orbit.combine
        (Orbit.combine (fold r J U n x.low y.low) (fold r J U n x.low y.high))
        (Orbit.combine (fold r J U n x.high y.low) (fold r J U n x.high y.high))
    else joined r J U x.root y.root

def card (r : Rules) (J : Four Interval) (U : Aim) (n : Nat) (x y : Stations.Tree) :
    Bool × Four Packet :=
  let p := x.root.edge
  let q := y.root.edge
  let area := product (p.b-p.a) (q.b-q.a) * unit / 452751216129820177
  let D := fold r J U n x y
  let h := fits x.root y.root 16 && check area D
  ⟨h,save4 fun s =>
    ⟨corners (at4 J s) p.left p.right q.left q.right,at4 D s,area,Sector.drift q⟩⟩

end Ray

end N18.Radial.MidCalc
