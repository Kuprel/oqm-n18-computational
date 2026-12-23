import N18.Radial.ChartMidPlain
import N18.Radial.ChartMidReceiptPad

namespace N18.Radial.Fast.Refine.Latitude.Tableau

open Porch (Saved Panel)
open Plain (raw kept line branch row square)
open Counter (Slip push)
open Terrace (baseLine)

def pick (w : Two Int) (d : Floor) (q : Panel) (B : List Slip) :=
  let v := raw q
  let f := kept v
  let a := if d.f = 0 ∧ d.t = 0 then false else Posting.floorWins d v f
  let send := fun (s : List Slip) (p : Saved) (h bill : Int) =>
    push s p h (if a then bill - p.point.fee else p.point.charge f.get)
  let C := send (send B q.f.f w.f d.f) q.f.t w.f d.f
  send (send C q.t.f w.t d.t) q.t.t w.t d.t

def cover : Nat → Terrace.Tree → Bool → Panel → List Slip → List Slip
  | _,.leaf w d,use,q,B => pick w (baseLine use d) q B
  | 0,.fork w d _ _ _,use,q,B => pick w (baseLine use d) q B
  | n+1,.fork w d s t u,use,q,B =>
    match (raw q).cut false with
    | none => pick w (baseLine use d) q B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover n node use (branch q m a b)
      sub true (sub false B)

variable {r : Fin 13 → Nat} {c : Nat}

def collect (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let shared := Terrace.prepare Z.depth W (Posting.ground H i W)
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          cover Z.depth shared (g.1 && g.2) (square i A j k g) E) D) C) B) []

def run (T : Depot.Roots r c) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (collect T Z H).reverse
  Counter.settle xs (Solve.flatten (Counter.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Tableau
