import N18.Radial.ChartMidDispatchFeed

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (lift deposit note)
open Chunks (Ledger)

def sample (w : @& Two Int) (q : @& Porch.Panel) (B : Ledger 1) : Ledger 1 :=
  let A := deposit B 0 (note (lift q.f.f) w.f 0)
  let A := deposit A 0 (note (lift q.f.t) w.f 0)
  let A := deposit A 0 (note (lift q.t.f) w.t 0)
  deposit A 0 (note (lift q.t.t) w.t 0)

/-- A coarse balance is a proposal only. Successful settlement checks
the early releases against the final prices, including both endpoints. -/
@[noinline] def rough {r : Fin 13 → Nat} {c : Nat} (T : Depot.Roots r c)
    (F : Forest.Trees r) :=
  let B := Fin.foldl 13 (fun B i =>
    let A := T.get i
    Fin.foldl (r i) (fun C j =>
      let w := match (F.get i).get j with
        | .leaf w _ | .fork w _ _ _ _ => w
      Fin.foldl c (fun D k =>
        allFour (fun E g => sample w (Porch.square i A j k g) E) D) C) B) (Ledger.zero 1)
  B.view

end N18.Radial.Fast.Refine.Latitude.Streaming
