import N18.Radial.ChartFastPool

namespace N18.Radial.Fast


def search {n : Nat} (cost : Fin n → Int) (m : Int) :
    Nat → Fin n → Fin n → Fin n × Fin n
  | 0,i,j => (i,j)
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then (i,j) else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if cost k ≤ m then search cost m fuel k j else search cost m fuel i k

variable {n : Nat}

def choose (cost : Fin (n+1) → Int) (m w : Int) : Piece (n+1) :=
  let top := Fin.last n
  if cost top ≤ m then ⟨top,top,w⟩ else
    let p := search cost m 16 0 top
    let x := cost p.1
    let y := cost p.2
    let v := if x ≤ m ∧ m < y then up ((y-m)*w) (y-x) else w
    ⟨p.1,p.2,max 0 (min v w)⟩


structure Bid (n : Nat) where
  prior : Sheet (n+1)
  rebate : Word
  upper : Bool

structure Totals (n : Nat) where
  booked : Sheet n
  spare : Int
  zero : Int
  gross : Int
  errors : Int

structure Site where
  w : Weights
  spare : Int
  zero : Int

def makeSite (w : Weights) (price corner : Axis → Int) : Site :=
  ⟨w,prodUp w.weight (max 0 (w.dot price - w.nominal.a)), prodUp w.weight (w.dot corner)⟩

def Totals.empty (n : Nat) : Totals n := ⟨Sheet.zero n,0,0,0,0⟩

namespace Bid
variable {n : Nat} (Q : Bid n)

def pay (a : Weights) := (Q.rebate.prod a.nominal).b

def part (a : Weights) (m : Int) :=
  choose (a.price Q.prior) (m - Q.pay a) a.weight

def cost (v : Sheet (n+1)) (a : Weights) (m : Int) (s : Piece (n+1)) :=
  if Q.upper then max (m*a.weight) (a.numerator s v + Q.pay a*a.weight) else 0

def error (v : Sheet (n+1)) (a : Weights) (m : Int) (s : Piece (n+1)) : Int :=
  if Q.upper then if 0 ≤ m then 0 else 1
  else if a.numerator s v ≤ m*a.weight then 0 else 1

def step (v : Sheet (n+1)) (B : Totals (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let s := Q.part w m
  let c := Q.cost v w m s
  let e := Q.error v w m s
  Totals.mk (B.booked.update w s) (B.spare+z.spare) (B.zero+z.zero) (B.gross+c) (B.errors+e)

end Bid
end N18.Radial.Fast
