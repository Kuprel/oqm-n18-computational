import N18.Radial.ChartMidPrice
import N18.Radial.ChartMidSite

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Box

namespace Site

def startData (pole : Bool) := if pole then Records.polar else Records.low
def endData (outer : Bool) := if outer then Records.outer else Records.high

theorem startSigns (p : Bool) : (startData p).Signs := by
  cases p
  · exact Data.signs ((Bool.and_eq_true _ _).mp Records.low_fields).1
  · exact Data.signs ((Bool.and_eq_true _ _).mp Records.polar_fields).1

theorem endSigns (w : Bool) : (endData w).Signs := by
  cases w
  · exact Data.signs ((Bool.and_eq_true _ _).mp Records.high_fields).1
  · exact Data.signs ((Bool.and_eq_true _ _).mp Records.outer_fields).1

theorem startModel (p : Bool) : (initial p).shape = (startData p).model (startSigns p) := by
  cases p <;> rfl

theorem endModel (w : Bool) : (final w).shape = (endData w).model (endSigns w) := by
  cases w <;> rfl

theorem short :
    (∀ p s, Cosine.short (Three.ofData (startData p) s) = true) ∧
    (∀ w s, Cosine.short (Three.ofData (endData w) s) = true) := by
  native_decide

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
