import N18.Radial.ChartLatitudeMeridianSparse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

namespace Grid
open Pole Arch.Fleet TinyNative.Delta.Quick

def unitCost (A : Meridian.Sector) (x : ℚ) (i : Axis) :=
  Shifted.mean A.band.P (gains A x) i

theorem zero (A : Meridian.Sector) {x : ℚ} (hx : x ≤ A.band.low) (i : Axis) :
    unitCost A x i = 0 := by
  have he : TinyNative.encode 0 = Fast.Word.zero := by rfl
  have hz (W : Fast.Word) : W.prod Fast.Word.zero = Fast.Word.zero := by
    simp [Fast.Word.prod,Fast.Word.isZero,Fast.Word.zero]
  rw [unitCost,Shifted.mean,gains,max_eq_left hx,sub_self,Shifted.moments,
    amounts,Native.get_ofFn,he,hz]
  rw [show Fast.Word.zero.b = 0 from rfl]
  simp [rat]

theorem extra (A : Meridian.Sector) (v : Meter.Grid) (D : TinyNative.Key → TinyNative.Node)
    (p w : Axis → ℚ) (i : Axis) :
    rat (v.get i) + unitCost A (spanAt D p w A) i ≤
      rat ((Meridian.add D p w v A).get i) := by
  simp only [Meridian.add]
  split
  next e => simp [zero A e]
  exact contribution _ _ _ _

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
