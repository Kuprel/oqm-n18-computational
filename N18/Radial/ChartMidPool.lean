import N18.Radial.ChartMidPeak
import N18.Radial.ChartMidShared

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Pool

structure Point where
  middle : Int
  width : Int

def support (A : Affine) (x : Cache 8 Int) : Point :=
  ⟨A.offset x.get,rootUp (A.square x.get)⟩

def Point.read (p : Point) (flip : Bool) :=
  Neg.neg ((-(if flip then -p.middle else p.middle) - p.width) / unit)

abbrev Nets (r c : Nat) (T : Type) := Cache (r+1) (Cache (c+1) T)

variable {r c : Nat}

def corners (R : Interval) (X : Cache (r+1) Circle) (Y : Cache (c+1) Circle) :
    Nets r c (Cache 8 Int) :=
  let y := cache (fun j => tones (Y.get j).cos)
  cache fun i =>
    let x := R.fraction (X.get i).sin
    cache fun j => vertex x (y.get j)

def sweep (A : Affine) (V : Nets r c (Cache 8 Int)) : Nets r c Point :=
  cache fun i => cache fun j => support A ((V.get i).get j)

def limit (a : Nets r c Point) (i : Fin r) (j : Fin c) (f : Bool) :=
  let b := a.get i.castSucc
  let d := a.get i.succ
  max (max ((b.get j.castSucc).read f) ((b.get j.succ).read f))
    (max ((d.get j.castSucc).read f) ((d.get j.succ).read f))

def price (a : Nets r c Point) (i : Fin r) (j : Fin c) (p : Packet) (R : Terms)
    (f : Bool) (d : Int) :=
  let z := if f then p.data.high else -p.data.low
  let t := limit a i j f + up (100000*R.norm + p.drift*R.trend + z*priceUnit) unit
  Ledger.integrate p.data.matrix 144115189 R.norm p.area d (coeff p.area d t) f

def put (a : Nets r c Point) (i : Fin r) (j : Fin c) (p : Packet) (R : Terms) (m : Int) :=
  price a i j p R (decide (m < 0)) (max 1 (mag m))

end Pool

end N18.Radial.MidCalc
