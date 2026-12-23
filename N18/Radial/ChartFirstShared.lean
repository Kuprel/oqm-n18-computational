import N18.Radial.ChartFirstTiers

namespace N18.Radial.Fast.Refine.Shared

open Pooled ByRule

variable {n k : Nat} {r : Fin 13 → Nat}

structure Neighbor where
  cut : Four Bool
  fee : Int

def absent : Neighbor := ⟨save4 fun _ => false, 0⟩

@[inline] def Neighbor.get (x : Neighbor) (g : Pair) := if at4 x.cut g then 0 else x.fee

/-- Locate each incident cell once and share its two cached rows across all four signs. -/
def neighbor (D : Pattern r k) (i : Fin 13) (j : Fin (r i+1)) (p : Fin (k+1)) (u v : Bool) :=
  atSide absent (fun l =>
    let row := (D.cuts.get i).get l
    let fee := ((D.mass.get i).get l).get u
    atSide absent (fun q => Neighbor.mk (row.get q) fee) p v) j u

def emit (Z : Test r k) (D : Pattern r k) (pay : Rule n)
    (B : Book n) (i : Fin 13) (j : Fin (r i+1)) (p : Fin (k+1)) :=
  let a := neighbor D i j p false false
  let b := neighbor D i j p false true
  let c := neighbor D i j p true false
  let d := neighbor D i j p true true
  let sites := ((Z.board.table.get i).get j).sites.get p
  let signed := ((Z.signed.get i).get j).get p
  allFour (fun t g =>
    let m := (a.get g + b.get g) + (c.get g + d.get g)
    if m = 0 then t else
      let w := (at4 sites g).w
      let y := at4 signed g
      let fee := (ShortProduct.Target.product Z.gamma w.nominal).b
      pay t {w with weight := m} (max 0 y.f + max 0 y.t - fee)) B

def decideAt (x y : Scores) (level : Int) (extra : Bool) :=
  x.mixed || y.mixed || (extra && x.need y level)

def splits (Z : Test r k) (i : Fin 13) (j : Fin (r i)) (l : Fin k) :=
  let rows := Z.signed.get i
  let lower := rows.get j.castSucc
  let upper := rows.get j.succ
  let a := lower.get l.castSucc
  let b := lower.get l.succ
  let c := upper.get l.castSucc
  let d := upper.get l.succ
  let w := ((Z.board.table.get i).get j.castSucc).sites.get l.castSucc
  save4 fun g =>
    let s (t : Bool) := Scores.mk ((at4 a g).get t) ((at4 b g).get t)
      ((at4 c g).get t) ((at4 d g).get t)
    let level := if (at4 w g).w.first.val < 16 then Word.unit/80 else Word.unit/1550
    decideAt (s false) (s true) level Z.extra

def plan (Z : Test r k) : Pattern r k :=
  ⟨keep fun i => cache fun j => cache (splits Z i j),
   keep fun i => cache fun j => save2 (rowSpan Z i j).weight⟩

def raw (Z : Test r k) (pay : Rule n) :=
  let D := plan Z
  let A := walk (ByRule.refined Z D pay) (Book.empty n)
  Fin.foldl 13 (fun u i =>
    Fin.foldl (r i+1) (fun v j =>
      Fin.foldl (k+1) (fun w l => emit Z D pay w i j l) v) u) A

def shift {s : Fin 13 → Nat} (e : r = s) (Z : Test r k) (pay : Rule n) :=
  raw (r:=s) (e ▸ Z) pay

def collect (Z : Test r k) (pay : Rule n) :=
  let R := cache r
  shift (s:=R.get) (rows_eq r) Z pay

end N18.Radial.Fast.Refine.Shared
