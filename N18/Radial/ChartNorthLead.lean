import N18.Radial.ChartFormula

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Threshold


def beam (c t : ℝ) (R : Frame) :=
  t * Hats.height R + √(1 - c^2) * √(1 - t^2) * (capAxis R).x

def width (c t : ℝ) (a : Bool) := 1 + sign a * c * t

theorem width_lower {c t : ℝ} (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1) (a : Bool) :
    1-c ≤ width c t a := by
  have h := mul_le_of_le_one_right hc ht.2
  have h' := mul_nonneg hc ht.1
  cases a <;> simp only [width,sign,Bool.false_eq_true,if_true,if_false] <;>
    linarith only [h,h',hc]

theorem projected (c t : ℝ) {R : Frame} (hR : Interior R) (a : Bool)
    (hw : 0 < width c t a) :
    width c t a * coord c t a (latitude R) (longitude R) =
      c * Hats.height R + sign a * beam c t R := by
  unfold beam coord axial transverse width at *
  rw [latitude_eq,cap_x hR]
  field_simp
  ring

variable {p t : ℝ} {R : Frame} (hp : 1/2 ≤ p) (hq : p < 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hR : Interior R)

include hp hq ht hR in
theorem channel_bound (P : Profile) (a : Bool)
    (hx : 0 ≤ coord (bias p) t a (latitude R) (longitude R)) :
    P.shape.ρ * coord (bias p) t a (latitude R) (longitude R) ≤
      channel P.shape true (bias p) t a (latitude R) (longitude R) := by
  have h := P.shape.first_bound (conditional hp hq (tilt t ht) a) (capAxis R)
  unfold N18.Interpolation.LabelLaw.Shape.first at h
  rw [projection hp hq ht hR,(components hp hq ht a).1,cap_height,
    abs_of_nonneg hx,show sign (bit (coord (bias p) t a (latitude R) (longitude R))) = 1
      by simp [sign,bit,hx],mul_one] at h
  simpa only [channel,if_true,latitude_eq,Hats.height] using h

theorem initial_rho (t : ℝ) : (initial t).shape.ρ = 19/25 := by
  unfold initial
  split <;> change ((19 / 25 : ℚ) : ℝ) = _ <;> norm_num

theorem actual_rho (P : Profile) (h : P.shape.ρ = 79/100)
    {d c t : ℝ} (hd : 0 < d) (a : Bool) :
    (1-c/d)*(initial t).shape.ρ + (c/d)*width d t a*P.shape.ρ =
    (79/100)*width c t a - (3/100)*(1-c/d) := by
  rw [initial_rho,h,width,width]
  field_simp
  ring

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
