import N18.Radial.ChartMidStations

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Orbit
open Stations (Rules)

structure Aim where
  field : Raster
  a : Limb.Prepared
  b : Limb.Prepared

def side (v : Int) (p : Pair) :=
  let a := mag v
  let f := decide (p.1 = false ∧ unit/2 < a ∧ a < unit*37/40)
  (decide (0 ≤ v) != f) == p.2

def faces (U : Aim) (x y : Stations.Band) : Four (Bool → Bool) :=
  let z := product x.mid.cos y.mid.cos
  let a := U.a.axis.project x.mid.sin z
  let b := U.b.axis.project x.mid.sin z
  save4 fun p s => if s then side a p else side b p

def tickets (J : Four Interval) (c : Pair → Bool → Bool) : Four Role :=
  save4 fun p => ⟨at4 J p,p.1,p.2,c p true,c p false⟩

def width (x y : Stations.Band) := max (x.edge.b-x.edge.a) (y.edge.b-y.edge.a) + 26

def fits (x y : Stations.Band) (n : Int) := decide (width x y * n ≤ unit)

def take (r : Rules) (U : Aim) (x y : Stations.Band) (R : Four Role) : Four Matrix9 :=
  if fits x y 2048 then Twin.tables U.a U.b x.k2.get y.k2.get r.n2.mass R else
  if fits x y 256 then Twin.tables U.a U.b x.k3.get y.k3.get r.n3.mass R else
  if fits x y 64 then Twin.tables U.a U.b x.k4.get y.k4.get r.n4.mass R else
  if fits x y 32 then Twin.tables U.a U.b x.k5.get y.k5.get r.n5.mass R else
    Twin.tables U.a U.b x.k7.get y.k7.get r.n7.mass R

def joined (r : Rules) (J : Four Interval) (U : Aim) (x y : Stations.Band) :=
  let c := at4 (faces U x y)
  let t := take r U x y (tickets J c)
  let f := Sector.fields U.field x.edge y.edge
  save4 fun p =>
    let h := Sector.settle U.field x.edge f p (c p)
    Summary.mk (at4 t p) h.lo h.hi

def combine (a b : Four Summary) :=
  save4 fun p => (at4 a p).join (at4 b p)

def fold (r : Rules) (J : Four Interval) (U : Aim) : Nat → Stations.Tree → Stations.Tree → Four Summary
  | 0,x,y => joined r J U x.root y.root
  | n+1,x,y =>
    if Sector.tests U.a.axis U.b.axis x.root.edge y.root.edge then
      combine
        (combine (fold r J U n x.low y.low) (fold r J U n x.low y.high))
        (combine (fold r J U n x.high y.low) (fold r J U n x.high y.high))
    else joined r J U x.root y.root

def check (area : Int) (D : Four Summary) :=
  let good := fun s => Sector.admissible area (at4 D s).matrix
  good (true,true) && good (true,false) && good (false,true) && good (false,false)

def card (r : Rules) (J : Four Interval) (U : Aim) (n : Nat) (x y : Stations.Tree) :
    Bool × Four Packet :=
  let p := x.root.edge
  let q := y.root.edge
  let area := product (p.b-p.a) (q.b-q.a) * unit / 452751216129820177
  let D := fold r J U n x y
  let h := fits x.root y.root 16 && check area D
  ⟨h,save4 fun s =>
    ⟨corners (at4 J s) p.left p.right q.left q.right,at4 D s,area,Sector.drift q⟩⟩

end Orbit

end N18.Radial.MidCalc
