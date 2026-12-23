import N18.Radial.ChartLatitudeMeridianDock
import N18.Radial.ChartLatitudeMeridianFast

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
open Pole

def peak (P : Vane.Pane) (i : Axis) :=
  Shifted.radial P i * Shifted.shape P.e.weights i.2.2

theorem peak_ok {P : Vane.Pane} {R : Frame} (h : Bound P true true R)
    (hR : Interior R) (i : Axis) :
    mark i (tag true true R) ≤ (peak P i:ℝ) := by
  rw [peak,Rat.cast_mul]
  exact (radial_le h hR i).trans (mul_le_mul_of_nonneg_left (h.shape_ok _)
    (Rat.cast_nonneg.mpr (le_max_left ..)))

theorem peak_nn {P : Vane.Pane} {R : Frame} (h : Bound P true true R) (i : Axis) :
    0 ≤ (peak P i:ℝ) := by
  rw [peak,Rat.cast_mul]
  exact mul_nonneg (Rat.cast_nonneg.mpr (le_max_left ..))
    ((Arch.Directed.shape_nn ..).trans (h.shape_ok _))

theorem upper_weight {S : Strip} {a : Arc} {w : Fast.Word}
    (hc : Calibrated a S.α S.β) (hw : w.interval.Holds S.k⁻¹) :
    S.weight ≤ ((max 0 (rat a.span.b) * max 0 (rat w.b) : ℚ) : ℝ) := by
  rw [Strip.weight,div_eq_mul_inv,Rat.cast_mul]
  exact mul_le_mul ((hold_rat (a:=a.span) hc.span).2.trans (Rat.cast_le.mpr (le_max_right ..)))
    ((hold_rat (a:=w) hw).2.trans (Rat.cast_le.mpr (le_max_right ..)))
    (inv_nonneg.mpr S.pos.le) (Rat.cast_nonneg.mpr (le_max_left ..))

def bounded (A : Meridian.Sector) (x : ℚ) (i : Axis) :=
  max 0 (Shifted.mean A.band.P (Dock.reduced A x) i)

theorem bounded_eq (A : Meridian.Sector) (x : ℚ) (i : Axis) :
    bounded A x i = max 0 (min (unitCost A x i) (peak A.band.P i * Dock.coverMass A x)) := by
  have h : 0 ≤ Shifted.radial A.band.P i := le_max_left ..
  rw [bounded,Shifted.mean,Dock.reduced,Native.get_ofFn,mul_min_of_nonneg _ _ h,
    ← mul_assoc,unitCost,Shifted.mean,peak]

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
