import N18.Radial.ChartFirstDecisions

namespace N18.Radial.Fast.Refine


namespace Pooled

variable {r : Fin 13 → Nat} {k n : Nat}

theorem rows_eq (r : Fin 13 → Nat) : r = (cache r).get := by
  funext i
  simp [cache,Cache.get]

def moveBook {s : Fin 13 → Nat} (e : r = s) (Z : Test r k) (P : Sheet (n+1)) :=
  book (r:=s) (e ▸ Z) P

/-- Materialize the thirteen row counts before walking through incident
cells. The geometric construction of a row count is never needed here. -/
def cachedBook (Z : Test r k) (P : Sheet (n+1)) :=
  let R := cache r
  moveBook (s:=R.get) (rows_eq r) Z P

def cached (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (X : Signed (fun i => r i+1) (k+1))
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := cachedBook Z P
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + Dense.cost V a) 0)

def cachedAt (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  cached D U dy M (signedData noLoss D I c t J) P extra depth q gamma fits

end Pooled

end N18.Radial.Fast.Refine
