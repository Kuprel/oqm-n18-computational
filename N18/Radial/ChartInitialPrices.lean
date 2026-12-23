import N18.Radial.ChartFastBlocks
import N18.Radial.ChartDataOuterLast1C60000T0

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


section
open Batch (outerEngine)
open Series (outerLast_1 outerLow_0)
open Fixed.Series (stride)

theorem initialPrices :
    Batch.Below (outerEngine.formula outerLast_1) (stride outerLast_1)
      outerEngine.A 11600 100000 60000 225000 ∧
    Batch.Above (outerEngine.formula outerLow_0) (stride outerLow_0)
      outerEngine.A 9020 45000 150000 60000 0 :=
  ⟨BlockOuterLast1C60000T0.result _ (List.mem_cons_self ..),
    Work693.result _ (List.mem_cons_self ..)⟩

end
end N18.Radial.Fast
