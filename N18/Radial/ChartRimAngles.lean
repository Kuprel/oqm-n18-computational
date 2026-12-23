import N18.Radial.ChartRimGeometry
import N18.Radial.ChartTinyAngle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Real Cap

theorem x_change {T : Tilt} (h : Near T) (R : Frame) {u : ℝ} (hz : Hats.height R ≤ u)
    (hf : (rect T.rot R).1 ≤ u) (hu : u < 1) :
    |Phase.x R^2 - cos (π*(rect T.rot R).2)^2| ≤ (71/100000)*u/(1-u^2) := by
  let f := (rect T.rot R).1
  let z := Hats.height R
  have hz0 : 0 ≤ z := abs_nonneg _
  have hu0 : 0 ≤ u := hz0.trans hz
  have hu1 : 0 < 1-u^2 := by nlinarith only [hu,hu0]
  have h₀ : 1-u^2 ≤ 1-Hats.height R^2 := sub_le_sub_left (pow_le_pow_left₀ hz0 hz _) _
  rw [le_div_iff₀ hu1,mul_comm]
  refine (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (hu1.le.trans h₀),← abs_mul,x_identity T R (hz.trans_lt hu),abs_mul]
  have hc := cos_bound (π*(rect T.rot R).2)
  rw [abs_of_nonneg (sub_nonneg.mpr hc.2)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hc.1)).trans ?_
  have he : |f-z| ≤ 355/1000000 := by
    refine (abs_sub_le f (T.xi R) z).trans ?_
    rw [abs_sub_comm _ z]
    change |(rect T.rot R).1-T.xi R| + |Hats.height R - T.xi R| ≤ _
    linarith only [h.norm R,h.height R]
  change |f^2-z^2| ≤ _
  rw [show f^2-z^2=(f-z)*(f+z) by ring,abs_mul]
  have ha : |f+z| ≤ 2*u := by
    rw [abs_of_nonneg (add_nonneg (rect_range _ _).1.1 hz0)]
    change f ≤ u at hf
    change z ≤ u at hz
    linarith only [hf,hz]
  linarith only [mul_le_mul he ha (abs_nonneg _) (by norm_num)]


end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
