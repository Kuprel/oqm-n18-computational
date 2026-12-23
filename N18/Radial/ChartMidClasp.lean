import N18.Radial.ChartMidCounter

namespace N18.Radial.Fast.Refine.Latitude.Counter

open Porch (Panel Saved)
open Timber (line)

def push (s : List Slip) (p : Saved) (w m : Int) := ticket p w m :: s

def pick (w : Two Int) (d : Floor) (q : Panel) (B : List Slip) :=
  let raw := Porch.view q
  let f := save2 raw.keep
  let a := if d.f = 0 ∧ d.t = 0 then false else Posting.floorWins d raw f
  let send (s : List Slip) (u v : Bool) :=
    let p := at4 q (u,v)
    push s p (w.get u) (if a then d.get u - p.point.fee else p.point.charge f.get)
  send (send (send (send B false false) false true) true false) true true

open Terrace (baseLine)

def cover : Nat → Terrace.Tree → Bool → Panel → List Slip → List Slip
  | _,.leaf w d,use,q,B => pick w (baseLine use d) q B
  | 0,.fork w d _ _ _,use,q,B => pick w (baseLine use d) q B
  | n+1,.fork w d s t u,use,q,B =>
    match (Porch.view q).cut false with
    | none => pick w (baseLine use d) q B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover n node use (Porch.branch q m a b)
      sub true (sub false B)


variable {r : Fin 13 → Nat} {c : Nat}

def collect (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := Depot.row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let shared := Terrace.prepare Z.depth W (Posting.ground H i W)
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          cover Z.depth shared (g.1 && g.2) (Porch.square i A j k g) E) D) C) B) []

end N18.Radial.Fast.Refine.Latitude.Counter
