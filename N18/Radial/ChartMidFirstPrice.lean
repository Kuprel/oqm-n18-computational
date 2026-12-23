import N18.Radial.ChartMidDenseProof
import N18.Radial.ChartMidFirstTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace First

def ceilingBound := Ledger.outerDen / 25000
def multiplier := Ledger.outerDen / 60000

theorem bounded :
    ((Book.decode (ticket.compute data)).compose (shellReal (strip.face false B))).Ceiling
      (1/25000) := by
  apply Mat.verify (b:=ceilingBound) (t:=multiplier)
  · have h := Fixed.down_le Ledger.outerDen (show (0:ℤ)<25000 by decide)
    rw [Int.cast_ofNat] at h
    change (Fixed.down Ledger.outerDen 25000:ℝ) ≤ _
    linarith only [h]
  · rw [ticket_value]
    native_decide

/-- A concrete 44-variable support test on the first pane. -/
theorem quantitative (p : V 89) (hp : p ∈ points false (shellReal B)) :
    (∫ R in pane.region, w.pay p (tag true true R) ∂uniform) ≤ 1/25000 :=
  strip.price_bound false B charge bounded p hp

end First

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
