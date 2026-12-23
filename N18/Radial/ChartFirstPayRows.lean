import N18.Radial.ChartFirstPriceRows

namespace N18.Radial.Fast.PriceRows.Direct

open Refine

variable {n k : Nat} {r : Fin 13 → Nat}

@[inline] def roundedUp (x y : UInt64) : Int :=
  (quotient x y + (rem x y + 2199023255551) / 2199023255552).toNat

def scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) (a : Block) (m : Int) :=
  if a.valid && PackedCost.fits m then
    let x := Limb.word m
    let A := Dense.increment P k j 0 (roundedUp x a.a)
    let B := Dense.increment A k j 1 (roundedUp x a.b)
    let C := Dense.increment B k j 2 (roundedUp x a.c)
    let D := Dense.increment C k j 3 (roundedUp x a.d)
    let E := Dense.increment D k j 4 (roundedUp x a.e)
    Dense.increment E k j 5 (roundedUp x a.f)
  else PackedCost.scatter P k j v m

def deposit (P : Sheet n) (k : Fin n) (w : Weights) (a b : Block) (m : Int) :=
  if m = 0 then P else
    let l := scatter P k w.first w.low a m
    scatter l k w.second w.high b m

def update (P : Sheet n) (w : Weights) (a b : Block) (s : Piece n) :=
  deposit (deposit P s.lo w a b s.amount) s.hi w a b (w.weight-s.amount)

@[inline] def partialCost (x y : Block) :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d + x.e*y.e + x.f*y.f

def guess (P : Table n) (i j : Fin 22) (a b : Block) (k : Fin n) :=
  let x := P.blocks.get k
  (partialCost a (x.get i) + partialCost b (x.get j) + 1048575) >>> 20

def search (P : Table n) (first second : Fin 22) (a b : Block)
    (m w : Int) (target : UInt64) :
    Nat → Fin n → Fin n → UInt64 → UInt64 → Piece n
  | 0,i,j,x,y => Quick.pick i j x y m w
  | fuel+1,i,j,x,y =>
    if j.val ≤ i.val + 1 then Quick.pick i j x y m w else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      let z := guess P first second a b k
      if z ≤ target then search P first second a b m w target fuel k j z y
      else search P first second a b m w target fuel i k x z

def offer (P : Table (n+1)) (u : Weights) (a b : Block) (m : Int) : Piece (n+1) :=
  if m < 0 then ⟨0,0,u.weight⟩ else
    let target := Quick.word m
    let top := Fin.last n
    let y := guess P u.first u.second a b top
    if y ≤ target then ⟨top,top,u.weight⟩ else
      let x := guess P u.first u.second a b 0
      if target < x then ⟨0,0,u.weight⟩
      else search P u.first u.second a b m u.weight target 16 0 top x y

def assign (P : Table (n+1)) (B : Book (n+1)) (w : Weights) (m : Int) :=
  let a := row w.low
  let b := row w.high
  let s := offer P w a b m
  Book.mk (update B.table w a b s) (⟨w,s,m*w.weight⟩::B.entries)

def apply (Q : Bid n) (P : Table (n+1)) (D : Pending (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let a := Q.pay w
  let x := row w.low
  let y := row w.high
  let s := (Limb.choose (quote P w x y) (m-a) w.weight).part
  Pending.mk (update D.booked w x y s) (D.spare+z.spare) (D.zero+z.zero)
    (D.errors+if 0 ≤ m then 0 else 1) (⟨w,m,s,a⟩::D.charges)

def certify (Q : Bid n) (P : Table (n+1)) (D : Totals (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let x := row w.low
  let y := row w.high
  let b := Limb.choose (quote P w x y) (m-Q.pay w) w.weight
  let s := b.part
  let bill := b.x*s.amount + b.y*(w.weight-s.amount)
  Totals.mk (update D.booked w x y s) (D.spare+z.spare) (D.zero+z.zero) D.gross
    (D.errors+if bill ≤ m*w.weight then 0 else 1)

def upper (Q : Bid n) (D : Board r k) (x : Field r k) :=
  Limb.walk (apply Q (table Q.prior)) D x (Pending.empty (n+1))

def lower (Q : Bid n) (D : Board r k) (x : Field r k) :=
  Limb.walk (certify Q (table Q.prior)) D x (Totals.empty (n+1))

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  let X := ShortProduct.Static.field D I c t J
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := ByRule.collect Z (assign (table P))
  let V := if dual then Cap.prices B U M W q else B.prices U M q
  V.passes V && fits (debit B V)

end N18.Radial.Fast.PriceRows.Direct
