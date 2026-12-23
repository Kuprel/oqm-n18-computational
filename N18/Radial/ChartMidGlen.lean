import N18.Radial.ChartMidPith

namespace N18.Radial.Fast.Refine.Latitude.Glen

open Till (Panel Note branch row square note)
open Signal (neg)
open Forest (Trees shift)
open Pith (line axis bill)
open Terrace (baseLine)

def pick (w : @& Two Int) (d : @& Floor) (q : @& Panel) (a b : Bool) (B : Array Note) :=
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
  (((B.push f).push g).push h).push i

def cover : Nat → @& Terrace.Tree → @& Floor → @& Panel → Array Note → Array Note
  | _,.leaf w _,d,q,B => pick w d q (!(neg q false)) (!(neg q true)) B
  | 0,.fork w _ _ _ _,d,q,B => pick w d q (!(neg q false)) (!(neg q true)) B
  | n+1,.fork w _ s t u,d,q,B =>
    let a := neg q false
    let b := neg q true
    match axis q a b with
    | none => pick w d q (!a) (!b) B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover n node (shift d a b) (branch q m a b)
      sub true (sub false B)

variable {r : Fin 13 → Nat} {c : Nat}

def collect (T : Depot.Roots r c) (F : Trees r) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      let shared := (F.get i).get j
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          cover Z.depth shared (baseLine (g.1 && g.2) d) (square i A j k g) E) D) C) B) #[]

def run (T : Depot.Roots r c) (F : Trees r) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := collect T F Z H
  Vault.settle xs (Solve.flatten (Vault.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Glen
