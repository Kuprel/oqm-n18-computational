import N18.Radial.ChartLatitudeMeridianBill
import N18.Radial.ChartTinyRamps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

theorem ramp_support {a b h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : h ≤ b)
    (z y : ℝ) : (a-h)*y+(a+h)*z ≤ ramps a b z y := by
  have x := mul_le_mul_of_nonneg_left (le_max_right 0 (y+z)) ha
  have u := mul_le_mul_of_nonneg_left (le_max_right 0 (z-y)) hh
  have v := mul_le_mul_of_nonneg_right hb (le_max_left 0 (z-y))
  unfold ramps
  linarith only [x,u,v]

variable {B : Meridian.Band} {R : Frame} {c : ℝ}

theorem Bound.range_price (h : Bound B.P true true R) (he : Interior R)
    (hc : c ∈ Icc (B.l:ℝ) B.r) (v w : Axis → ℚ) (q : ℚ) :
    bill mark (fun i => (v i:ℝ)) (northTag R) + c*
      (bill mark (fun i => (w i:ℝ)) (northTag R) -
        ((B.a:ℝ)+q)*Hats.height R) ≤ (B.bill Pole.Native.table v w q:ℝ) := by
  rw [Meridian.Band.bill,Rat.cast_max,← Rat.cast_add]
  rcases le_total (bill mark (fun i => (w i:ℝ)) (northTag R) -
    ((B.a+q:ℚ):ℝ)*Hats.height R) 0 with a|a
  · exact le_max_of_le_left ((add_le_add le_rfl
      (mul_le_mul_of_nonpos_right hc.1 a)).trans (h.corner_price he v w (B.a+q) B.l))
  exact le_max_of_le_right ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc.2 a)).trans (h.corner_price he v w (B.a+q) B.r))


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
