import N18.Radial.RecordOuter
import N18.Radial.DataParity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Records

theorem outer_fields :
    (outer.checkSigns 14 && outer.parity) = true := by native_decide

end Records

end
end N18.Interpolation.LabelLaw.Ball
