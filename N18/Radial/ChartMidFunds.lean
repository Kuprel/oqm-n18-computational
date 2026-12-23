import N18.Radial.ChartMidTally

namespace N18.Radial.Fast.Refine.Latitude.Chunks

open Express Solve
variable {r : Fin 13 → Nat} {c n : Nat}

def propose (M : Market) (z D A : Sheet 1) (xs : Active) :
    Nat → Nat → Sheet 1 → Joint.Offer
  | 0,_,_ => ⟨A,D,xs⟩
  | k+1,last,B =>
    let h := Joint.mean A B
    let out := release xs h
    if out.2.size = xs.size then ⟨A,D,xs⟩ else
      let E := minus D out.1
      if out.2.size = last then ⟨h,E,out.2⟩ else
        propose M z D A xs k out.2.size (ask M z E)

def next (M : Market) (z D : Sheet 1) (xs : Active) :=
  let A := ask M z D
  let out := release xs A
  if out.2.size < xs.size then Joint.Offer.mk A (minus D out.1) out.2 else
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
  let A := debit xs
  (rounds M z fuel A.mass A.active []).toArray


def settle (xs : List Asset) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := credit xs v
  let pr := M.actual ⟨S.cash,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && decide (S.allocations.foldl (fun m e => m + fee P e) 0 = 0)

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := inventory (Posting.collect Z H Express.gather)
  settle xs (flatten (Chunks.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Chunks
