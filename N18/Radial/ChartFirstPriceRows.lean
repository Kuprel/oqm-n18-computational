import N18.Radial.ChartFirstShortSweep

namespace N18.Radial.Fast.PriceRows

open Refine

/-- Cache the six prices belonging to one latitude. A row outside the
word range is read again from the full integer sheet. -/
structure Block where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  valid : Bool

@[noinline] def allowed (a b c d e f : Int) :=
  let good := PackedCost.fits
  (good a && (good b && good c)) && (good d && (good e && good f))

def pack (a b c d e f : Int) :=
  Block.mk (Limb.word a) (Limb.word b) (Limb.word c) (Limb.word d) (Limb.word e)
    (Limb.word f) (allowed a b c d e f)

def row (v : Slot → Int) :=
  pack (v (true,0)) (v (true,1)) (v (true,2))
    (v (false,0)) (v (false,1)) (v (false,2))

structure Table (n : Nat) where
  raw : Sheet n
  blocks : Cache n (Cache 22 Block)

variable {n : Nat}

def table (P : Sheet n) : Table n :=
  ⟨P,cache fun k => cache fun j =>
    let q := Dense.within P k j
    pack (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)⟩

@[inline] def rem (x y : UInt64) := x*y % 2199023255552

def dot (x y : Block) : PackedCost.Terms :=
  let u := quotient x.a y.a + (quotient x.b y.b + quotient x.c y.c)
  let v := quotient x.d y.d + (quotient x.e y.e + quotient x.f y.f)
  let p := rem x.a y.a + (rem x.b y.b + rem x.c y.c)
  let q := rem x.d y.d + (rem x.e y.e + rem x.f y.f)
  ⟨u+v,p+q,x.valid && y.valid⟩

def quote (P : Table n) (w : Weights) (u v : Block) (k : Fin n) :=
  let t := P.blocks.get k
  let z := PackedCost.merge (dot u (t.get w.first)) (dot v (t.get w.second))
  if z.ok then PackedCost.finish z else w.price P.raw k

def numerator (P : Table n) (w : Weights) (s : Piece n) :=
  let a := row w.low
  let b := row w.high
  (if s.amount == 0 then 0 else quote P w a b s.lo * s.amount) +
    (if s.amount == w.weight then 0 else quote P w a b s.hi * (w.weight-s.amount))

def cost (P : Table n) (a : Charge n) :=
  max 0 (numerator P a.weights a.piece - a.available)

def charge (P : Table n) (p : Payment n) :=
  max (p.m*p.w.weight) (numerator P p.w p.share + p.rebate*p.w.weight)

def due (D : Pending n) (V : Sheet n) :=
  let H := table V
  D.charges.foldl (fun m p => m + charge H p) 0

def debit (B : Book n) (V : Sheet n) :=
  let H := table V
  B.entries.foldl (fun s p => s + cost H p) 0

def choose (P : Table (n+1)) (w : Weights) (m : Int) :=
  let a := row w.low
  let b := row w.high
  Limb.choose (quote P w a b) m w.weight

def apply (Q : Bid n) (P : Table (n+1)) (D : Pending (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let a := Q.pay w
  let s := (choose P w (m-a)).part
  Pending.mk (PackedCost.update D.booked w s) (D.spare+z.spare) (D.zero+z.zero)
    (D.errors+if 0 ≤ m then 0 else 1) (⟨w,m,s,a⟩::D.charges)

def certify (Q : Bid n) (P : Table (n+1)) (D : Totals (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let b := choose P w (m-Q.pay w)
  let s := b.part
  let bill := b.x*s.amount + b.y*(w.weight-s.amount)
  Totals.mk (PackedCost.update D.booked w s) (D.spare+z.spare) (D.zero+z.zero) D.gross
    (D.errors+if bill ≤ m*w.weight then 0 else 1)

variable {r : Fin 13 → Nat} {k : Nat}

def upper (Q : Bid n) (D : Board r k) (x : Field r k) :=
  Limb.walk (apply Q (table Q.prior)) D x (Pending.empty (n+1))

def lower (Q : Bid n) (D : Board r k) (x : Field r k) :=
  Limb.walk (certify Q (table Q.prior)) D x (Totals.empty (n+1))

end N18.Radial.Fast.PriceRows
