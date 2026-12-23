import N18.Radial.ChartLatitudeJoint

namespace N18.Radial.Fast.Refine.Latitude.Advance

open Solve Express
variable {r : Fin 13 → Nat} {c : Nat}

/-- The sample proposes only the highest price levels. The final check
uses the full list of assets with their original weights. -/
def stride (s : Nat × Assets) (e : Asset) :=
  if s.1 = 30 then (0,enter s.2 e) else (s.1+1,s.2)

def estimate (M : Market) (z D : Sheet 1) (p : Int) :=
  ask M z (Sheet.tabulate fun _ i => up (D.atKey 0 i * 31 * p) 1000)

def sample (M : Market) (z : Sheet 1) (xs : List Asset) :=
  let h := (xs.foldl stride (0,⟨Sheet.zero 1,#[]⟩)).2
  let hi := estimate M z h.mass 1050
  let y := h.active.foldl (remove (PriceRows.table hi)) (Sheet.zero 1,#[])
  let lo := estimate M z (minus h.mass y.1) 1080
  (lo,hi)

def retain (v : PriceRows.Table 1) (D : Assets) (e : Asset) :=
  if e.m = 0 || e.m < PriceRows.quote v e.w e.a e.b 0 then enter D e
  else D

def guides (xs : List Asset) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let v := sample M z xs
  let a := xs.foldl (retain (PriceRows.table v.1)) ⟨Sheet.zero 1,#[]⟩
  (Joint.rounds M z fuel a.mass a.active [v.1,v.2]).toArray

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := inventory (Posting.collect Z H Express.gather)
  settle xs (flatten (Advance.guides xs R M fuel)) R M ||
    settle xs (flatten (Joint.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Advance
