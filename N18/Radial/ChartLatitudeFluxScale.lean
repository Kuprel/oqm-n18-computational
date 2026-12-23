import N18.Radial.ChartLatitudeFluxTrack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

variable {T : Tilt} {a b l r m : ℝ}

theorem span_pos (T : Tilt) : 0 < 1-T.c^2 := by
  nlinarith only [T.bias.1,T.bias.2]

theorem scale_le (ha : -T.c ≤ a) (hb : b ≤ T.c) (hab : a ≤ b) :
    a*b ≤ T.c^2 := by
  have u := abs_le.mpr (show -T.c ≤ a ∧ a ≤ T.c from ⟨ha,hab.trans hb⟩)
  have v := abs_le.mpr (show -T.c ≤ b ∧ b ≤ T.c from ⟨ha.trans hab,hb⟩)
  rw [sq]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul u v (abs_nonneg _) T.bias.1)

theorem weight (ha : -T.c ≤ a) (hb : b ≤ T.c) (hab : a ≤ b)
    (hg : 1-track T a*track T b ≤ m) :
    track T b - track T a ≤ (b-a) / (1-T.c^2) * m := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (span_pos T)]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (scale_le ha hb hab) 1)
    (sub_nonneg.mpr (track_mono ha hab))) ?_
  rw [track_length ha hab]
  exact mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hab)

theorem rect_min {x y u : ℝ} (hx : x ∈ Icc l r)
    (ha : u ≤ l*y) (hb : u ≤ r*y) : u ≤ x*y := by
  rcases le_total 0 y with a|a
  · exact ha.trans (mul_le_mul_of_nonneg_right hx.1 a)
  exact hb.trans (mul_le_mul_of_nonpos_right hx.2 a)

def metric (l r : ℝ) := 1-min (l*l) (min (l*r) (r*r))

theorem metric_bound {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    1-x*y ≤ metric l r := by
  refine sub_le_sub_left (rect_min hx ?_ ?_) 1
  · rw [mul_comm l y]
    exact rect_min hy (min_le_left ..)
      ((min_le_right ..).trans (by rw [mul_comm r l]; exact min_le_left ..))
  rw [mul_comm r y]
  exact rect_min hy ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..))

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
