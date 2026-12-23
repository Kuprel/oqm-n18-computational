import N18.Radial.ChartLatitudeExpress

namespace N18.Radial.Fast.Refine.Latitude.Flash
open Solve Express
variable {r : Fin 13 → Nat} {c n : Nat}

/-- Cheap proposal only. The settlement books and checks every charge at full weight. -/
def sample (state : Nat × Assets) (e : Asset) :=
  let i := state.1
  let d := state.2
  let j := if i = 15 then 0 else i+1
  if i != 0 && i != 6 && i != 9 && i != 15 then (j,d) else
  let u := { e.w with weight := 4 * e.w.weight }
  let m := Posting.deposit d.mass 0 u e.a e.b
  let a := if e.m = 0 then d.active else d.active.push ⟨u,e.a,e.b,e.m⟩
  (j,Assets.mk m a)

def guides (xs : List Asset) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let A := (xs.foldl sample (0,⟨Sheet.zero 1,#[]⟩)).2
  (iterate M z fuel A.mass A.active []).toArray

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := inventory (Posting.collect Z H Express.gather)
  settle xs (flatten (Flash.guides xs R M fuel)) R M ||
    settle xs (flatten (clearing xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Flash
