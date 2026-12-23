import N18.Radial.ChartLatitudeExpress

namespace N18.Radial.Fast.Refine.Latitude.Joint

open Solve Express
variable {r : Fin 13 → Nat} {c : Nat}

/-- Group bids against the mean price before and after a proposed release.
Only the independent settlement checks below decide whether to accept it. -/
def mean (A B : Sheet 1) : Sheet 1 :=
  Sheet.tabulate fun _ i => up (A.atKey 0 i + B.atKey 0 i) 2

structure Offer where
  price : Sheet 1
  mass : Sheet 1
  waiting : Active

def propose (M : Market) (z D A : Sheet 1) (xs : Active) :
    Nat → Nat → Sheet 1 → Offer
  | 0,_,_ => ⟨A,D,xs⟩
  | k+1,last,B =>
    let h := mean A B
    let out := xs.foldl (remove (PriceRows.table h)) (Sheet.zero 1,#[])
    if out.2.size = xs.size then ⟨A,D,xs⟩ else
      let E := minus D out.1
      if out.2.size = last then ⟨h,E,out.2⟩ else
        propose M z D A xs k out.2.size (ask M z E)

def next (M : Market) (z D : Sheet 1) (xs : Active) :=
  let A := ask M z D
  let out := xs.foldl (remove (PriceRows.table A)) (Sheet.zero 1,#[])
  if out.2.size < xs.size then Offer.mk A (minus D out.1) out.2 else
    propose M z D A xs 42 (xs.size+1) (Sheet.zero 1)

def rounds (M : Market) (z : Sheet 1) :
    Nat → Sheet 1 → Active → List (Sheet 1) → List (Sheet 1)
  | 0,D,_,vs => ask M z D :: vs
  | fuel+1,D,xs,vs =>
    if xs.isEmpty then ask M z D :: vs else
      let q := next M z D xs
      if q.waiting.size = xs.size then q.price::vs else
        rounds M z fuel q.mass q.waiting (q.price::vs)

def guides (xs : List Asset) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let A := xs.foldl enter ⟨Sheet.zero 1,#[]⟩
  (rounds M z fuel A.mass A.active []).toArray

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := inventory (Posting.collect Z H Express.gather)
  settle xs (flatten (Joint.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Joint
