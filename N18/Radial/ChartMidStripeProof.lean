import N18.Radial.ChartMidStripe
import N18.Radial.ChartMidOrbitBatch

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Stripe
open Limb (Prepared)
variable {n : ℕ} (a b : Prepared) (s t : Knots n Circle)

theorem sample_eq :
    sampleGrid a b (rows a b s) (columns t) = Blaze.sampleGrid a b s t := by
  simp only [sampleGrid,Blaze.sampleGrid,rows,columns,knot_eq]
  rfl

theorem table_eq (r : Role) :
    table (rows a b s) (columns t) r (Blaze.sampleGrid a b s t) =
      Direct.table r (Blaze.sampleGrid a b s t) := by
  simp only [table,rows,columns,knot_eq,Blaze.sampleGrid,Direct.table,cell_eq]
  rfl

theorem tables_eq (w : Cache n Int) (roles : Four Role) :
    tables a b s t w roles = Twin.tables a b s t w roles := by
  simp only [tables,sample_eq,Twin.tables,share,Twin.share,pieces,Twin.pieces,rim,Twin.rim,
    matrix,Direct.matrix,table_eq]

end Stripe

end N18.Radial.MidCalc
