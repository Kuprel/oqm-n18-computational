import N18.Radial.ChartFirstSpan

namespace N18.Radial.Fast.Refine


structure Spot where
  data : Weights
  signed : Two Int
  fee : Int

namespace Spot
variable (a b : Spot)

def mean (x y : Int) := up (x+y) 2

def average (p q : Slot → Int) :=
  let v := keep6 fun i => mean (p i) (q i)
  from6 v

def midpoint : Spot :=
  let w := { a.data with low := average a.data.low b.data.low
                         high := average a.data.high b.data.high }
  ⟨w,save2 (fun s => (a.signed.get s + b.signed.get s)/2),mean a.fee b.fee⟩

def weight (w : Int) := { a.data with weight := w }

def charge (signs : Bool → Bool) :=
  (if signs false then a.signed.f else 0) + (if signs true then a.signed.t else 0) - a.fee

end Spot

abbrev Quad := Four Spot

namespace Quad
variable (q : Quad)

@[inline] def corner (u v : Bool) := at4 q (u,v)

def midline (along : Bool) :=
  save2 fun b =>
    if along then (q.corner false b).midpoint (q.corner true b)
    else (q.corner b false).midpoint (q.corner b true)

def branch (M : Two Spot) (along s : Bool) : Quad :=
  save4 fun a => if along then
    if a.1 = s then at4 q a else M.get a.2
  else if a.2 = s then at4 q a else M.get a.1

def settle {n : Nat} (W : Spacing) (signs : Bool → Bool)
    (P : Sheet (n+1)) (B : Book (n+1)) :=
  let w := save2 W.weight
  issue P (fun u v => (q.corner u v).weight (w.get u))
    (fun u v => (q.corner u v).charge signs) B

end Quad

end N18.Radial.Fast.Refine
