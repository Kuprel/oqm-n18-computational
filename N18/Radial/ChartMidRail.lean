import N18.Radial.ChartMidPorch

namespace N18.Radial.Fast.Refine.Latitude.Porch

variable {r : Fin 13 → Nat} {c : Nat}

def row (Z : Test r c) (i : Fin 13) :=
  let p := Z.board.table.get i
  let d := Z.signed.get i
  cache fun j => cache fun k => save4 fun g =>
    let w := (at4 ((p.get j).sites.get k) g).w
    save ⟨w,at4 ((d.get j).get k) g,(Z.gamma.prod w.nominal).b⟩

def square (i : Fin 13) {n : Nat} (A : Cache (n+1) (Cache (c+1) Panel))
    (j : Fin n) (k : Fin c) (g : Pair) : Panel :=
  let q := save4 fun t =>
    at4 ((A.get (endpoint j t.1)).get (endpoint k t.2)) g
  if i.val = 0 ∧ j.val = 0 ∧ g = (true,true) then
    save4 fun a => if a.1 then at4 q a else save (Basal.reset (at4 q a).point)
  else q

def collect (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row Z i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let shared := Terrace.prepare Z.depth W (Posting.ground H i W)
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          cover Z.depth shared (g.1 && g.2) (square i A j k g) E) D) C) B) []

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (collect Z H).reverse
  Chunks.settle xs (Solve.flatten (Chunks.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Porch
