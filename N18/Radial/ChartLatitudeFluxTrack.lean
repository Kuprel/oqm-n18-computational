import N18.Radial.ChartLatitudeFluxEdges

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

def track (T : Tilt) (a : ℝ) := (T.t+a)/(1+a*T.t)

variable {T : Tilt} {a b m : ℝ}

theorem away (ha : -T.c ≤ a) : 0 < 1+a*T.t := by
  have g := mul_le_mul_of_nonneg_right ha T.tilt.1
  have j := mul_le_mul_of_nonneg_left T.tilt.2 T.bias.1
  linarith only [g,j,T.bias.2]

theorem track_mono (ha : -T.c ≤ a) (hab : a ≤ b) : track T a ≤ track T b := by
  rw [track,track,div_le_div_iff₀ (away ha) (away (ha.trans hab))]
  have h := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg T.s)
  rw [T.s_sq] at h
  nlinarith only [h]

theorem track_split (ha : -T.c ≤ a) (hab : a ≤ b)
    (hm : m ∈ Icc (track T a) (track T b)) :
    ∃ u ∈ Icc a b, track T u = m := by
  have hc : ContinuousOn (track T) (Icc a b) :=
    (continuousOn_const.add continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (fun _ hx => (away (ha.trans hx.1)).ne')
  exact intermediate_value_Icc hab hc hm

theorem track_length (ha : -T.c ≤ a) (hab : a ≤ b) :
    (track T b-track T a)*(1-a*b) = (b-a)*(1-track T a*track T b) := by
  have h₀ := (away ha).ne'
  have h₁ := (away (ha.trans hab)).ne'
  have eu : track T a * (1+a*T.t) = T.t+a := div_mul_cancel₀ _ h₀
  have ev : track T b * (1+b*T.t) = T.t+b := div_mul_cancel₀ _ h₁
  linear_combination (1-a*track T a)*ev - (1-b*track T b)*eu

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
