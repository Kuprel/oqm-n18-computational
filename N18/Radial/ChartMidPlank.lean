import N18.Radial.ChartMidTimber
import N18.Radial.ChartMidClearing

namespace N18.Radial.Fast.Refine.Latitude.Timber

open Porch (Saved Panel save branch view row square)
open Terrace (baseLine)

def middle (x y : Saved) : Saved :=
  if h : x.a.valid = true ∧ y.a.valid = true ∧ x.b.valid = true ∧ y.b.valid = true then
    let l := average x.a y.a
    let u := average x.b y.b
    let w := { x.point.data with low := unpack l, high := unpack u }
    let signed := save2 fun s => (x.point.signed.get s + y.point.signed.get s)/2
    let p := Spot.mk w signed (Spot.mean x.point.fee y.point.fee)
    ⟨p,l,u,
      (roundtrip (bounded_avg (bounded_row x.ha h.1) (bounded_row y.ha h.2.1)) rfl).symm,
      (roundtrip (bounded_avg (bounded_row x.hb h.2.2.1) (bounded_row y.hb h.2.2.2)) rfl).symm⟩
  else save (Porch.midpoint x.point y.point)

def line (q : Panel) (a : Bool) : Two Saved :=
  save2 fun b =>
    if a then middle (at4 q (false,b)) (at4 q (true,b))
    else middle (at4 q (b,false)) (at4 q (b,true))

def cover : Nat → Terrace.Tree → Bool → Panel → List Express.Asset → List Express.Asset
  | _,.leaf w d,use,q,B => Porch.pick w (baseLine use d) q B
  | 0,.fork w d _ _ _,use,q,B => Porch.pick w (baseLine use d) q B
  | n+1,.fork w d s t u,use,q,B =>
    match (view q).cut false with
    | none => Porch.pick w (baseLine use d) q B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover n node use (branch q m a b)
      sub true (sub false B)

variable {r : Fin 13 → Nat} {c : Nat}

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
  Tender.settle xs (Solve.flatten (Tender.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Timber
