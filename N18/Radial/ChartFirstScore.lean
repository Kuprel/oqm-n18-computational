import N18.Radial.ChartFirstReserve
import N18.Radial.ChartFirstSample

namespace N18.Radial.Fast.Refine


variable {r : Fin 13 → Nat} {k n : Nat}

def score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (X : Signed (fun i => r i+1) (k+1)) (P : Sheet (n+1))
    (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let T : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  (T.collect P).verify U M q fits

def scoreAt (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  score D U dy M (signedData noLoss D I c t J) P extra depth q gamma fits

end N18.Radial.Fast.Refine
