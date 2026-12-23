import N18.Radial.ChartFirstFixedTilt

namespace N18.Radial.Fast.PackedCost

@[inline] def fits (x : Int) := decide (0 ≤ x ∧ x < 140737488355328)

structure Terms where
  major : UInt64
  minor : UInt64
  ok : Bool

@[inline] def term (x y : Int) :=
  let a := Limb.word x
  let b := Limb.word y
  Terms.mk (quotient a b) (a*b % 2199023255552) (fits x && fits y)

@[inline] def merge (a b : Terms) :=
  Terms.mk (a.major + b.major) (a.minor + b.minor) (a.ok && b.ok)

@[inline] def finish (t : Terms) : Int :=
  (t.major + (t.minor + 2199023255551) / 2199023255552).toNat

def times (x y : Int) :=
  let p := term x y
  if p.ok then finish p else prodUp x y

variable {n : Nat}

@[inline] def six (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) :=
  let a := term (v (true,0)) (Refine.Dense.within P k j 0)
  let b := term (v (true,1)) (Refine.Dense.within P k j 1)
  let c := term (v (true,2)) (Refine.Dense.within P k j 2)
  let d := term (v (false,0)) (Refine.Dense.within P k j 3)
  let e := term (v (false,1)) (Refine.Dense.within P k j 4)
  let f := term (v (false,2)) (Refine.Dense.within P k j 5)
  merge (merge a (merge b c)) (merge d (merge e f))

def price (P : Sheet n) (w : Weights) (k : Fin n) :=
  let a := merge (six P k w.first w.low) (six P k w.second w.high)
  if a.ok then finish a else w.price P k

def scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) (m : Int) :=
  let a := P.insert k (j,true,0) (times m (v (true,0)))
  let b := a.insert k (j,true,1) (times m (v (true,1)))
  let c := b.insert k (j,true,2) (times m (v (true,2)))
  let d := c.insert k (j,false,0) (times m (v (false,0)))
  let e := d.insert k (j,false,1) (times m (v (false,1)))
  e.insert k (j,false,2) (times m (v (false,2)))

def deposit (P : Sheet n) (k : Fin n) (w : Weights) (m : Int) :=
  if m = 0 then P else
    let l := scatter P k w.first w.low m
    scatter l k w.second w.high m

def update (P : Sheet n) (w : Weights) (s : Piece n) :=
  deposit (deposit P s.lo w s.amount) s.hi w (w.weight-s.amount)

def numerator (w : Weights) (s : Piece n) (V : Sheet n) :=
  (if s.amount == 0 then 0 else price V w s.lo * s.amount) +
    (if s.amount == w.weight then 0 else price V w s.hi * (w.weight-s.amount))


open Refine

def assign (P : Quick.Guide (n+1)) (B : Book (n+1)) (w : Weights) (m : Int) :=
  let s := Quick.offer P w m
  Book.mk (update B.table w s) (⟨w,s,m*w.weight⟩::B.entries)

def cost (V : Sheet n) (a : Charge n) :=
  max 0 (numerator a.weights a.piece V - a.available)

def apply (Q : Bid n) (D : Pending (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let a := Q.pay w
  let s := (Limb.choose (price Q.prior w) (m-a) w.weight).part
  Pending.mk (update D.booked w s) (D.spare+z.spare) (D.zero+z.zero)
    (D.errors+if 0 ≤ m then 0 else 1) (⟨w,m,s,a⟩::D.charges)

def charge (V : Sheet n) (p : Payment n) :=
  max (p.m*p.w.weight) (numerator p.w p.share V + p.rebate*p.w.weight)

def due (D : Pending n) (V : Sheet n) :=
  D.charges.foldl (fun m p => m + charge V p) 0

end N18.Radial.Fast.PackedCost
