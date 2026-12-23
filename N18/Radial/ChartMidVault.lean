import N18.Radial.ChartMidSignal

namespace N18.Radial.Fast.Refine.Latitude.Vault
open Terrace (baseLine)

open Till (Panel Corner Note scores bill note branch line row square enter rounds deposit paid)
open Signal (neg axis)
open Chunks (Ledger)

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

def cover : Nat → @& Terrace.Tree → Bool → @& Panel → Array Note → Array Note
  | _,.leaf w d,use,q,B => pick w (baseLine use d) q (!(neg q false)) (!(neg q true)) B
  | 0,.fork w d _ _ _,use,q,B => pick w (baseLine use d) q (!(neg q false)) (!(neg q true)) B
  | n+1,.fork w d s t u,use,q,B =>
    let a := neg q false
    let b := neg q true
    match axis q a b with
    | none => pick w (baseLine use d) q (!a) (!b) B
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
          cover Z.depth shared (g.1 && g.2) (square i A j k g) E) D) C) B) #[]

def guides (xs : Array Note) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let A := xs.foldl enter (Ledger.zero 1,#[])
  (rounds M z fuel A.1.view A.2 []).toArray

variable {n : Nat}

abbrev Bills (n : Nat) := Ledger n × Array (Note × Fin n)

def issue (v : PriceRows.Table (n+1)) (S : Bills (n+1)) (e : Note) : Bills (n+1) :=
  let k := Till.tier v e
  (deposit S.1 k e,S.2.push (e,k))

def settle (xs : Array Note) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := xs.foldl (issue (PriceRows.table v)) (Ledger.zero _,#[])
  let pr := M.actual ⟨S.1.view,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && S.2.all (paid P)

def run (T : Depot.Roots r c) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := collect T Z H
  settle xs (Solve.flatten (guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Vault
