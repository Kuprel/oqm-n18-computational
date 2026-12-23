import N18.Radial.ChartMidAuction

namespace N18.Radial.Fast.Refine.Latitude.Depot

open Porch (Panel Saved save square)

variable {r : Fin 13 → Nat} {c : Nat}

abbrev Roots (r : Fin 13 → Nat) (c : Nat) :=
  Family (fun i => Cache (r i+1) (Cache (c+1) Panel))

/-- The packed price rows depend only on the board and can be reused
across both axes of a batch. -/
@[noinline] def board (D : Board (fun i => r i+1) (c+1)) : Roots r c :=
  keep fun i =>
    let p := D.table.get i
    cache fun j => cache fun k => save4 fun g =>
      let w := (at4 ((p.get j).sites.get k) g).w
      save ⟨w,⟨0,0⟩,(Word.zero.prod w.nominal).b⟩

def assign (x : @& Saved) (s : Two Int) : Saved :=
  ⟨{ x.point with signed := s },x.a,x.b,x.ha,x.hb⟩

def row (T : Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13) :=
  let p := T.get i
  let d := X.get i
  cache fun j => cache fun k => save4 fun g =>
    assign (at4 ((p.get j).get k) g) (at4 ((d.get j).get k) g)

def collect (T : Roots r c) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let shared := Terrace.prepare Z.depth W (Posting.ground H i W)
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          Timber.cover Z.depth shared (g.1 && g.2) (square i A j k g) E) D) C) B) []

def run (T : Roots r c) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (collect T Z H).reverse
  Bracket.settle xs (Solve.flatten (Auction.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Depot
