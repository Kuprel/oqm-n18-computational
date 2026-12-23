import N18.Radial.ChartMidTillRun

namespace N18.Radial.Fast.Refine.Latitude.Signal
open Terrace (baseLine)

open Till (Panel Corner Note scores bill note branch line row square settle guides)

@[inline] def negative (a b c d : Int) :=
  decide (a < 0) || decide (b < 0) || decide (c < 0) || decide (d < 0)

@[inline] def positive (a b c d : Int) :=
  decide (0 < a) || decide (0 < b) || decide (0 < c) || decide (0 < d)

@[inline] def neg (q : @& Panel) (i : Bool) :=
  if i then negative q.f.f.t q.f.t.t q.t.f.t q.t.t.t
  else negative q.f.f.f q.f.t.f q.t.f.f q.t.t.f

@[inline] def pos (q : @& Panel) (i : Bool) :=
  if i then positive q.f.f.t q.f.t.t q.t.f.t q.t.t.t
  else positive q.f.f.f q.f.t.f q.t.f.f q.t.t.f

@[inline] def axis (q : @& Panel) (a b : Bool) :=
  let xf := a && pos q false
  let yf := b && pos q true
  if xf || yf then
    let x := scores q false
    let y := scores q true
    if xf && yf then some (decide (x.dx+y.dx ≤ x.dy+y.dy))
    else if xf then some (decide (x.dx ≤ x.dy))
    else some (decide (y.dx ≤ y.dy))
  else none

def pick (w : Two Int) (d : Floor) (q : @& Panel) (a b : Bool) (B : List Note) :=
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
          cover Z.depth shared (g.1 && g.2) (square i A j k g) E) D) C) B) []

def run (T : Depot.Roots r c) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (collect T Z H).reverse
  settle xs (Solve.flatten (guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Signal
