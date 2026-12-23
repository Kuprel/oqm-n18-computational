import N18.Radial.ChartFirstNeighborhood

namespace N18.Radial.Fast.Refine


namespace Pooled
variable {r : Fin 13 → Nat} {k n : Nat}

/-- Determine the four cut decisions from the signed fields alone. Nominal
costs and complete weight vectors are needed only on the selected cells. -/
def decisions (Z : Test r k) (i : Fin 13) (j : Fin (r i)) (l : Fin k) :=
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
    ((s false).cutting (s true) level Z.extra).isSome

def layout (Z : Test r k) : Pattern r k :=
  ⟨keep fun i => cache fun j => cache (decisions Z i j),
   keep fun i => cache fun j => save2 (rowSpan Z i j).weight⟩

def book (Z : Test r k) (P : Sheet (n+1)) :=
  let D := layout Z
  let A := walk (refined Z D P) (Book.empty (n+1))
  walk (single Z D P) A

def check (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (X : Signed (fun i => r i+1) (k+1))
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := book Z P
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + Dense.cost V a) 0)

def atPoint (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  check D U dy M (signedData noLoss D I c t J) P extra depth q gamma fits

end Pooled

end N18.Radial.Fast.Refine
