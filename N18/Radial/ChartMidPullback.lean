import N18.Radial.ChartMidLedger

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

namespace Ledger

def outerDen := den*priceUnit*priceUnit

def project {n k : Nat} (P : Ledger n) (U : Block n (k+1)) : Block (k+1) (k+1) :=
  let V := materialize U
  let H := materialize (fun i j => sumI fun h => P.K i h * V h j)
  let b := cache (fun j => priceUnit * sumI fun h => V h j * P.vec.get h)
  let t := P.base*priceUnit*priceUnit
  materialize (fun i j => (sumI fun h => V h i * H h j) +
    if i = 0 then b.get j + (if j = 0 then t else 0) else 0)

end Ledger

end N18.Radial.MidCalc
