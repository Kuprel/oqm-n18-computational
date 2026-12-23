import N18.Radial.ChartRimGeometry
import N18.Radial.WindowCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Real


theorem lastAngle (T : Tilt) (h : |arcsin T.t-arc 999999985022| ≤ rad 174) : Near T := by
  have u := (abs_sub_le_iff.mp ((abs_cos_sub_cos_le _ _).trans h)).1
  rw [arc,cos_arcsin,cos_arcsin] at u
  have v : √(1-((999999985022:ℝ)/1000000000000)^2) ≤ 174/1000000 := by
    rw [sqrt_le_iff]
    norm_num
  have a : T.s ≤ 348/1000000 := by
    norm_num [rad] at u v
    unfold Tilt.s
    linarith only [u,v]
  have f := pow_le_pow_left₀ (show 0 ≤ T.s from sqrt_nonneg _) a 2
  unfold Near
  by_contra! q
  have r := pow_lt_pow_left₀ q T.tilt.1 (show 2 ≠ 0 by norm_num)
  linarith only [r,T.s_sq,f]

theorem finalVertex : 999999985022 ∈ p89_3.heights ∧ 69857 ∈ p89_3.biases := by
  decide +kernel

theorem lastBias {p : ℝ} (hp : p ≤ 107/200) (h : |2*p-1-rad 69857| ≤ rad 144) :
    N18.bias p ∈ Icc (rad 69713) (rad 70000) := by
  norm_num [bias,rad,abs_le] at *
  constructor <;> linarith

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
