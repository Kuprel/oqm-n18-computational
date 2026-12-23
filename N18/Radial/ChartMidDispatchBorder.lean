import N18.Radial.ChartMidDispatchSlope

namespace N18.Radial.Fast.Refine.Latitude.Border

open Till (Panel Corner branch row square note)
open Signal (neg)
open Forest (Trees shift)
open Pith (line charge bill)
open Terrace (baseLine)
open Streaming (Bin add empty)

@[inline] def low (x y : @& Corner) : Corner :=
  {x with t := min x.t y.t, f := min x.f y.f}

def shared (x y : @& Panel) : Panel :=
  Two.mk (Two.mk (low x.t.t y.t.t) (low x.t.f y.t.f))
    (Two.mk (low x.f.t y.f.t) (low x.f.f y.f.f))

structure Mask where
  left : Bool
  right : Bool
  flat : Bool

def select (q : @& Panel) (d : @& Floor) : Mask :=
  let a := !(neg q false)
  let b := !(neg q true)
  let f := if d.f = 0 ∧ d.t = 0 then false else
    decide (charge a b q.f.f < d.f) || decide (charge a b q.f.t < d.f) ||
    decide (charge a b q.t.f < d.t) || decide (charge a b q.t.t < d.t)
  ⟨a,b,f⟩

@[inline] def price (u : @& Mask) (d : Int) (x : @& Corner) :=
  if u.flat then d-x.fee else bill u.left u.right x

def post (P : @& PriceRows.Table 1) (w : @& Two Int) (d : @& Floor) (u : @& Mask)
    (q : @& Panel) (B : Bin) :=
  let f := note q.f.f w.f (price u d.f q.f.f)
  let g := note q.f.t w.f (price u d.f q.f.t)
  let h := note q.t.f w.t (price u d.t q.t.f)
  let i := note q.t.t w.t (price u d.t q.t.t)
  add P (add P (add P (add P B f) g) h) i

abbrev PairBin := Bin × Bin

def emit (P : @& PriceRows.Table 1) (w : @& Two Int) (d : @& Floor)
    (u : @& Mask) (x y : @& Panel) (B : PairBin) :=
  (post P w d u x B.1,post P w d u y B.2)

def cover (z : Int) (P : PriceRows.Table 1) :
    Nat → @& Terrace.Tree → @& Floor → @& Panel → @& Panel → PairBin → PairBin
  | _,.leaf w _,d,x,y,B => emit P w d (select (shared x y) d) x y B
  | 0,.fork w _ _ _ _,d,x,y,B => emit P w d (select (shared x y) d) x y B
  | n+1,.fork w _ s t u,d,x,y,B =>
    let q := shared x y
    let a := neg q false
    let b := neg q true
    match LocalSplit.choose z q a b with
    | none => emit P w d (select q d) x y B
    | some a =>
      let l := line x a
      let r := line y a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover z P n node (shift d a b) (branch x l a b) (branch y r a b)
      sub true (sub false B)

variable {r : Fin 13 → Nat} {c : Nat}

@[noinline] def collect (z : Int) (P : PriceRows.Table 1) (T : Depot.Roots r c)
    (F : Trees r) (Z : Test r c) (Y : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    let E := row T Y i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      let tree := (F.get i).get j
      Fin.foldl c (fun D k =>
        allFour (fun L g =>
          cover z P Z.depth tree (baseLine (g.1 && g.2) d) (square i A j k g)
            (square i E j k g) L) D) C) B) (empty,empty)

end N18.Radial.Fast.Refine.Latitude.Border
