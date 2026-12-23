import N18.Radial.ChartMidFuel

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Fuel

def lower (A : Affine) : Affine :=
  ⟨A.center,cache fun i => cache fun j =>
    (if j.val ≤ i.val then A.dot i j else 0) +
    (if j.val < i.val then A.dot j i else 0)⟩

def charge {r c : Nat} (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int))
    (T : Terms) (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :=
  let a := Pool.sweep (lower T.rows) V
  let h := Pool.accumulate fun j => sweep a j (P.get j) T (m j)
  Ledger.scatter e.get h

end Fuel

end N18.Radial.MidCalc
