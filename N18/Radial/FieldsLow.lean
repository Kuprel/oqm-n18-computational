import N18.Radial.RecordLow
import N18.Radial.DataParity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Records

theorem low_fields :
    (low.checkSigns 14 && low.parity) = true := by native_decide

end Records

end
end N18.Interpolation.LabelLaw.Ball
