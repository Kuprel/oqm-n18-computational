import N18.Radial.ChartMidTillZone
import N18.Radial.ChartMidTillInvoice

namespace N18.Radial.Fast.Refine.Latitude.Till
open Terrace (baseLine)

@[inline] def bill (a b : Bool) (p : @& Corner) :=
  (if a then p.f else 0) + (if b then p.t else 0) - p.fee

def pick (w : Two Int) (d : Floor) (q : Panel) (B : List Note) :=
  let a := decide (0 ≤ (scores q false).minimum)
  let b := decide (0 ≤ (scores q true).minimum)
  let ff := bill a b q.f.f
  let ft := bill a b q.f.t
  let tf := bill a b q.t.f
  let tt := bill a b q.t.t
  let use := if d.f = 0 ∧ d.t = 0 then false else
    decide (ff < d.f - q.f.f.fee) || decide (ft < d.f - q.f.t.fee) ||
    decide (tf < d.t - q.t.f.fee) || decide (tt < d.t - q.t.t.fee)
  let f := note q.f.f w.f (if use then d.f - q.f.f.fee else ff)
  let g := note q.f.t w.f (if use then d.f - q.f.t.fee else ft)
  let h := note q.t.f w.t (if use then d.t - q.t.f.fee else tf)
  let i := note q.t.t w.t (if use then d.t - q.t.t.fee else tt)
  i::h::g::f::B

def cover : Nat → Terrace.Tree → Bool → Panel → List Note → List Note
  | _,.leaf w d,use,q,B => pick w (baseLine use d) q B
  | 0,.fork w d _ _ _,use,q,B => pick w (baseLine use d) q B
  | n+1,.fork w d s t u,use,q,B =>
    match cut q with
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
  settle xs (Solve.flatten (guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Till
