import N18.Radial.ChartTinyFlux
import N18.Radial.ChartTinyEven

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole Real

theorem x_identity (T : Tilt) (R : Frame) (hz : Hats.height R < 1) :
    (1-Hats.height R^2) * (Phase.x R^2 - cos (π*(rect T.rot R).2)^2) =
      ((rect T.rot R).1^2 - Hats.height R^2) * (1 - cos (π*(rect T.rot R).2)^2) := by
  let D := T.rot
  let f := (rect D R).1
  let y := (rect D R).2
  have hf : f ∈ Icc 0 1 := (rect_range D R).1
  have ha : xCoord D f y ^ 2 + zCoord D f y ^ 2 =
      f^2+(1-f^2)*cos (π*y)^2 := by
    rw [xCoord,mul_pow,D.unit,one_mul,zCoord]
    have eq := congrArg (· * (f^2+(side f y)^2)) D.norm
    have hb : (side f y)^2 = (1-f^2)*cos (π*y)^2 := by
      rw [side,mul_pow,sq_sqrt (by nlinarith only [hf.1,hf.2])]
    linarith only [eq,hb]
  have hq : Hats.height R^2 = zCoord D f y^2 := by
    rw [rect_height D R,mul_pow,fold_sq,one_mul]
  have h0 : 0 ≤ Hats.height R := abs_nonneg _
  have hp : 0 < 1-Hats.height R^2 := by nlinarith only [hz,h0]
  have gx : (1-Hats.height R^2) * Phase.x R^2 = xCoord D f y^2 := by
    rw [rect_cos D R,div_pow,mul_pow,fold_sq,one_mul,
      ← hq,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  rw [mul_sub,gx,hq]
  change xCoord D f y ^ 2 - (1-zCoord D f y ^ 2)*cos (π*y)^2 =
    (f^2-zCoord D f y ^ 2)*(1-cos (π*y)^2)
  linarith only [ha]

theorem x_change {T : Tilt} (h : Near T) (R : Frame) {u : ℝ} (hz : Hats.height R ≤ u)
    (hf : (rect T.rot R).1 ≤ u) (hu : u < 1) :
    |Phase.x R^2 - cos (π*(rect T.rot R).2)^2| ≤ (3/12500)*u/(1-u^2) := by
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
  have he : |f-z| ≤ 12/100000 := by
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

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
