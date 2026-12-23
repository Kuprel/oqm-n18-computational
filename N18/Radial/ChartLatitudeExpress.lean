import N18.Radial.ChartLatitudeSolve

namespace N18.Radial.Fast.Refine.Latitude.Express

open Solve
variable {r : Fin 13 → Nat} {c n : Nat}

def gather : ByRule.Rule 1 := fun B w m =>
  ⟨B.table,⟨w,⟨0,0,0⟩,m⟩::B.entries⟩

structure Asset where
  w : Weights
  m : Int
  a : PriceRows.Block
  b : PriceRows.Block
  ha : a = PriceRows.row w.low
  hb : b = PriceRows.row w.high

def pack (e : Charge 1) : Asset :=
  let w := e.weights
  ⟨w,e.available,PriceRows.row w.low,PriceRows.row w.high,rfl,rfl⟩

def inventory (B : Book 1) :=
  B.entries.foldl (fun xs e => pack e :: xs) []

structure Assets where
  mass : Sheet 1
  active : Active

def enter (D : Assets) (e : Asset) :=
  let m := Posting.deposit D.mass 0 e.w e.a e.b
  let a := if e.m = 0 then D.active else D.active.push ⟨e.w,e.a,e.b,e.m⟩
  Assets.mk m a

def clearing (xs : List Asset) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let A := xs.foldl enter ⟨Sheet.zero 1,#[]⟩
  (iterate M z fuel A.mass A.active []).toArray

structure Allocation (n : Nat) where
  item : Asset
  level : Fin n

structure Summary (n : Nat) where
  cash : Sheet n
  allocations : List (Allocation n)

def issue (v : PriceRows.Table (n+1)) (S : Summary (n+1)) (e : Asset) :=
  let k := Posting.tier v e.w e.a e.b e.m
  Summary.mk (Posting.deposit S.cash k e.w e.a e.b) (⟨e,k⟩::S.allocations)

def fee (v : PriceRows.Table n) (p : Allocation n) :=
  let e := p.item
  if e.w.weight = 0 then 0 else
    max 0 ((PriceRows.quote v e.w e.a e.b p.level - e.m)*e.w.weight)

def settle (xs : List Asset) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := xs.foldl (issue (PriceRows.table v)) ⟨Sheet.zero _,[]⟩
  let pr := M.actual ⟨S.cash,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && decide (S.allocations.foldl (fun m e => m + fee P e) 0 = 0)

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := inventory (Posting.collect Z H gather)
  settle xs (flatten (clearing xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Express
