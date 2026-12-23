import N18.Radial.ChartFirstMotionField
import N18.Radial.ChartNorthRectangle

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {c n : Nat}

abbrev PairField (r : Fin 13 → Nat) (c : Nat) := Two (Signed r c)

/-- Evaluate a tilt at both bias endpoints, retaining the result for the next tilt strip. -/
def line (D : Board r c) (I : Input) (J : Edges.Store) (b : Bool → Word) (t : Word) :
    PairField r c :=
  save2 fun i => ShortProduct.Sparse.field D I (b i) t J

def merge (x y : PairField r c) : Signed r c :=
  Rectangle.merge (save4 fun e => (if e.2 then y else x).get e.1)

def book (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (depth : Nat) (V : Sheet (n+1)) :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  Z.collectFloor H V

end N18.Radial.Fast.Refine.Panel
