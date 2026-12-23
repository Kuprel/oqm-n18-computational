import N18.Radial.ChartFirstDense

namespace N18.Radial.Fast.Refine


namespace Pooled

variable {r : Fin 13 → Nat} {c n : Nat}
abbrev Vertex (r : Fin 13 → Nat) (c : Nat) := Cell (fun i => r i+1) (c+1)

/-- The incident cell presenting this vertex as its chosen endpoint.
There is one missing cell for each boundary direction. -/
@[inline] def atSide {k : Nat} {α : Type} (z : α) (f : Fin k → α)
    (j : Fin (k+1)) (b : Bool) : α :=
  if b then
    if h : 0 < j.val then f ⟨j.val-1,by omega⟩ else z
  else if h : j.val < k then f ⟨j.val,h⟩ else z

@[inline] def atCorner {α : Type} (z : α) (f : Cell r c → α)
    (p : Vertex r c) (u v : Bool) : α :=
  atSide z (fun j => atSide z
    (fun k => f (p.1,⟨p.2.1.1,j⟩,k)) p.2.2 v) p.2.1.2 u

def spot (Z : Test r c) (p : Vertex r c) : Spot :=
  let a := Z.board.table.get p.2.1.1
  let d := Z.signed.get p.2.1.1
  let w := (at4 ((a.get p.2.1.2).sites.get p.2.2) p.1).w
  ⟨w,at4 ((d.get p.2.1.2).get p.2.2) p.1,(Z.gamma.prod w.nominal).b⟩

def best (s : Spot) :=
  max 0 s.signed.f + max 0 s.signed.t - s.fee

def rowSpan (Z : Test r c) (i : Fin 13) (j : Fin (r i)) : Spacing :=
  let a := Z.board.table.get i
  let ends := save2 fun s =>
    let v := a.get (endpoint j s)
    Ridge.mk v.z v.l
  ⟨Z.dy.get i,c,ends⟩

structure Pattern (r : Fin 13 → Nat) (c : Nat) where
  cuts : Family (fun i => Cache (r i) (Cache c (Four Bool)))
  mass : Family (fun i => Cache (r i) (Two Int))

def pattern (Z : Test r c) : Pattern r c :=
  ⟨keep fun i => cache fun j => cache fun k =>
      save4 fun g => ((Z.quad (g,⟨i,j⟩,k)).cut Z.extra).isSome,
   keep fun i => cache fun j => save2 (rowSpan Z i j).weight⟩

@[inline] def divided (D : Pattern r c) (x : Cell r c) :=
  at4 (((D.cuts.get x.2.1.1).get x.2.1.2).get x.2.2) x.1

@[inline] def part (D : Pattern r c) (x : Cell r c) (u : Bool) :=
  if divided D x then 0 else ((D.mass.get x.2.1.1).get x.2.1.2).get u

/-- A coarse corner is counted here exactly when its cell is not split.
All its incident unsplit cells can use one rank allocation. -/
def total (D : Pattern r c) (p : Vertex r c) :=
  let value (u v : Bool) := atCorner 0 (fun x => part D x u) p u v
  (value false false + value false true) + (value true false + value true true)

def refined (Z : Test r c) (D : Pattern r c) (P : Sheet (n+1))
    (B : Book (n+1)) (x : Cell r c) :=
  if divided D x then Dense.process Z.extra P Z.depth (Z.spacing x) (Z.quad x) B else B

def single (Z : Test r c) (D : Pattern r c) (P : Sheet (n+1))
    (B : Book (n+1)) (p : Vertex r c) :=
  let m := total D p
  if m = 0 then B else
    let a := spot Z p
    Dense.assign P B (a.weight m) (best a)

def collect (Z : Test r c) (P : Sheet (n+1)) :=
  let D := pattern Z
  let A := walk (refined Z D P) (Book.empty (n+1))
  walk (single Z D P) A

def score {k : Nat} (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (X : Signed (fun i => r i+1) (k+1))
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := collect Z P
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + Dense.cost V a) 0)

end Pooled

end N18.Radial.Fast.Refine
