import N18.Radial.ChartMidDense

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Ledger

variable {n k : Nat}

def collapse (e : Fin n → Fin k) (p : Fin k) (f : Fin n → Int) :=
  sumI fun i => if e i = p then f i else 0

/-- Pad a local ledger with zeros, allowing repeated column indices. -/
def scatter (e : Fin n → Fin k) (A : Ledger n) : Ledger k :=
  let r := cache e
  let V := cache fun i => cache fun j => collapse r.get j (A.K i)
  let z := cache fun _ : Fin k => (0:Int)
  let U := cache fun p =>
    if ∃ i, r.get i = p then
      cache fun q => collapse r.get p (fun i => (V.get i).get q)
    else z
  ⟨U,cache fun p => collapse r.get p A.vec.get,A.base⟩

end Ledger

end N18.Radial.MidCalc
