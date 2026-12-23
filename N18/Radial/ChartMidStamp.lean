import N18.Radial.ChartMidClerkSettle
import N18.Radial.ChartMidCounter

namespace N18.Radial.Fast.PriceRows.Stamp

open Refine.Latitude
open Chunks (Ledger)
open Clerk (Cell Account Register Item)
variable {r : Fin 13 → Nat} {k n : Nat}

def pay (z : Word) (w : @& Weights) :=
  if w.nominal.isZero then 0 else Clerk.pay z w

def deposit (p : Ledger n) (i : Fin n) (v : @& Cell) (m : Int) :=
  match p with
  | .plain _ => Clerk.deposit p i v m
  | .grid g =>
    if m = 0 then p else
    if v.a.valid && v.b.valid && PackedCost.fits m then
      let x := Limb.word m
      .grid (Counter.scatter (Counter.scatter g i v.z.w.first v.a x) i v.z.w.second v.b x)
    else Clerk.deposit p i v m

def update (p : Ledger n) (v : @& Cell) (s : @& Piece n) :=
  let a := deposit p s.lo v s.amount
  deposit a s.hi v (v.z.w.weight-s.amount)

def under (P : @& Table n) (v : @& Cell) (m : Int) (u : UInt64) (k : Fin n) :=
  let t := P.blocks.get k
  let x := t.get v.z.w.first
  let y := t.get v.z.w.second
  let fallback := fun _ : Unit => decide (Tender.value P v.z.w v.a v.b k ≤ m)
  if x.valid && y.valid then
    Bracket.test (Bracket.add (Bracket.dot v.a x) (Bracket.dot v.b y)) u fallback
  else fallback ()

def search (P : @& Table n) (v : @& Cell) (m : Int) (u : UInt64) :
    Nat → Fin n → Fin n → Piece n
  | 0,i,j => Clerk.finish P v m i j
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then Clerk.finish P v m i j else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if under P v m u k then search P v m u fuel k j
      else search P v m u fuel i k

def choose (P : @& Table (n+1)) (v : @& Cell) (m : Int) :=
  if v.a.valid && v.b.valid && PackedCost.fits m then
    let top := Fin.last n
    let u := Limb.word m * 128
    if under P v m u top then Piece.mk top top v.z.w.weight
    else search P v m u 16 0 top
  else Clerk.choose P v m

def enter (Q : @& Bid n) (P : @& Table (n+1)) (D : Account (n+1)) (v : @& Cell) (m : Int) :=
  let a := pay Q.rebate v.z.w
  let s := choose P v (m-a)
  Account.mk (update D.cash v s) (D.spare+v.z.spare) (D.zero+v.z.zero)
    (D.errors + if 0 ≤ m then 0 else 1) (⟨v,m,s,a⟩::D.charges)

def each (Q : @& Bid n) (P : @& Table (n+1)) (D : Account (n+1)) (v : @& Four Cell) (m : @& Four Int) :=
  let a := enter Q P D v.t.t m.t.t
  let b := enter Q P a v.t.f m.t.f
  let c := enter Q P b v.f.t m.f.t
  enter Q P c v.f.f m.f.f

def walk (Q : Bid n) (P : Table (n+1)) (D : Register r k) (X : Field r k)
    (start : Account (n+1)) :=
  Fin.foldl 13 (fun u i =>
    let h := D.get i
    let p := X.get i
    Fin.foldl (r i) (fun v j =>
      let s := h.get j
      let f := p.get j
      Fin.foldl k (fun w t =>
        let a := s.get t
        let m := f.get t
        each Q P w a m) v) u) start

@[noinline] def upper (Q : Bid n) (D : Register r k) (X : Field r k) :=
  walk Q (table Q.prior) D X (Clerk.blank (n+1))

def settle (D : Register r k) (X : Field r k) (M : Market) (q : Nat)
    (z : Word) (P : Sheet (n+1)) (fits : Int → Bool) :=
  let B := upper ⟨P,z,true⟩ D X
  let V := Tiers.actual M B.totals q
  decide (B.errors = 0) && fits (Clerk.due B V) && V.passes V

end N18.Radial.Fast.PriceRows.Stamp
