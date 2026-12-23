import N18.Radial.RecordHigh
import N18.Radial.DataParity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Records

theorem high_fields :
    (high.checkSigns 14 && high.parity) = true := by native_decide

end Records

end
end N18.Interpolation.LabelLaw.Ball
