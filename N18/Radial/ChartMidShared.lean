import N18.Radial.ChartMidRaster

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

def fourMeans {n : Nat} (a b : Axis) (u v : Knots n Circle)
    (weights : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let z := tabulate a b u v
  save4 (fun p => (at4 roles p).fast weights z)

structure Terms where
  rows : Affine
  norm : Int
  trend : Int

structure Packet where
  frame : Corners
  data : Summary
  area : Int
  drift : Int

def Packet.limit (p : Packet) (R : Terms) (f : Bool) :=
  let x := p.frame
  let A := R.rows
  max (max (A.support x.ac.get f) (A.support x.ad.get f))
    (max (A.support x.bc.get f) (A.support x.bd.get f))

def Packet.top (p : Packet) (R : Terms) (f : Bool) :=
  let z := if f then p.data.high else -p.data.low
  p.limit R f + Fast.up (100000*R.norm + p.drift*R.trend + z*priceUnit) unit

def coeff (a d m : Int) :=
  if m ≤ 0 then 0 else
    if m ≤ d then Fast.up (a*m*priceUnit*priceDen) (unit*(m+d)^2)
    else Fast.up (a*priceUnit*priceDen) (unit*4*d)

def Packet.price (p : Packet) (R : Terms) (f : Bool) (d : Int) :=
  let a := coeff p.area d (p.top R f)
  Ledger.integrate p.data.matrix 144115189 R.norm p.area d a f

def Packet.tally (p : Packet) (R : Terms) (f : Bool) (d : Int) (previous : Ledger 9) :=
  let a := coeff p.area d (p.top R f)
  if a == 0 && !f then previous else
    previous.add (Ledger.integrate p.data.matrix 144115189 R.norm p.area d a f)

end N18.Radial.MidCalc
