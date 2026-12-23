import N18.Radial.ChartMidDispatchSkip

namespace N18.Radial.Fast.Refine.Latitude.LocalSplit

open Streaming (pick Bin empty)

open Till (Panel Note branch row square note)
open Signal (neg)
open Forest (Trees shift)
open Pith (line charge)
open Terrace (baseLine)

def choose (z : Int) (q : @& Panel) (a b : Bool) :=
  match Pith.axis q a b with
  | some t => some t
  | none =>
    if a && b then none else
      let m := charge (!a) (!b) q.f.f
      let n := charge (!a) (!b) q.f.t
      let p := charge (!a) (!b) q.t.f
      let t := charge (!a) (!b) q.t.t
      let lo := min (min m n) (min p t)
      if lo < z && lo + lo < max (max m n) (max p t) then
        some (Pith.ascend m n p t)
      else none

def cover (z : Int) (P : PriceRows.Table 1) : Nat → @& Terrace.Tree → @& Floor → @& Panel → Bin → Bin
  | _,.leaf w _,d,q,B => Streaming.pick P w d q (!(neg q false)) (!(neg q true)) B
  | 0,.fork w _ _ _ _,d,q,B => Streaming.pick P w d q (!(neg q false)) (!(neg q true)) B
  | n+1,.fork w _ s t u,d,q,B =>
    let a := neg q false
    let b := neg q true
    match choose z q a b with
    | none => Streaming.pick P w d q (!a) (!b) B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover z P n node (shift d a b) (branch q m a b)
      sub true (sub false B)

variable {r : Fin 13 → Nat} {c : Nat}

def collect (z : Int) (P : PriceRows.Table 1) (T : Depot.Roots r c) (F : Trees r) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      let shared := (F.get i).get j
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          cover z P Z.depth shared (baseLine (g.1 && g.2) d) (square i A j k g) E) D) C) B) empty

end N18.Radial.Fast.Refine.Latitude.LocalSplit
