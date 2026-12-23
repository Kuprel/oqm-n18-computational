import N18.Radial.ChartFirstBook

namespace N18.Radial.Fast.Refine

variable {n : Nat}

def issue (P : Sheet (n+1)) (w : Bool → Bool → Weights)
    (m : Bool → Bool → Int) (B : Book (n+1)) :=
  let row (D : Book (n+1)) (u : Bool) :=
    (D.add P (w u false) (m u false)).add P (w u true) (m u true)
  row (row B false) true

end N18.Radial.Fast.Refine
