import N18.Radial.ChartMidVault

namespace N18.Radial.Fast.Refine.Latitude.Forest

open Till (Panel Note line branch row square)
open Signal (neg axis)
open Terrace (baseLine)

@[inline] def shift (d : @& Floor) (a b : Bool) :=
  if a then if d.f = 0 ∧ d.t = 0 then d else d.branch true b
  else d

def cover : Nat → @& Terrace.Tree → @& Floor → @& Panel → Array Note → Array Note
  | _,.leaf w _,d,q,B => Vault.pick w d q (!(neg q false)) (!(neg q true)) B
  | 0,.fork w _ _ _ _,d,q,B => Vault.pick w d q (!(neg q false)) (!(neg q true)) B
  | n+1,.fork w _ s t u,d,q,B =>
    let a := neg q false
    let b := neg q true
    match axis q a b with
    | none => Vault.pick w d q (!a) (!b) B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover n node (shift d a b) (branch q m a b)
      sub true (sub false B)

variable {r : Fin 13 → Nat} {c : Nat}

abbrev Trees (r : Fin 13 → Nat) := Family fun i => Cache (r i) Terrace.Tree

def spacing (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (i : Fin 13) (j : Fin (r i)) : Spacing :=
  let p := D.table.get i
  let ends := save2 fun s =>
    let v := p.get (endpoint j s)
    Ridge.mk v.z v.l
  ⟨dy.get i,c,ends⟩

@[noinline] def prepare (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word) (limit : Nat) : Trees r :=
  keep fun i => cache fun j => Terrace.prepare limit (spacing D dy i j) ⟨0,0⟩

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

end N18.Radial.Fast.Refine.Latitude.Forest
