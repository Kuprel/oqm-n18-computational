import N18.Radial.ChartNorthLead

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Threshold


variable {p t d m₀ : ℝ} {R : Frame}
    (hp : 1/2 ≤ p) (hq : p < 1) (ht : t ∈ Icc (0:ℝ) 1) (hR : Interior R)
    (P : Profile) (h : P.shape.ρ = 79/100) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : bias p ∈ Icc (0:ℝ) d) (hl : m₀ ∈ Icc (0:ℝ) (79/100))
    (hr : 3/100*(1-bias p/d) ≤ (79/100-m₀)*(1-bias p))

include hp hq ht hR h hd hc hl hr

theorem branch (a : Bool) :
    m₀ * max 0 (bias p*Hats.height R + sign a * beam (bias p) t R) ≤
    max 0 (raw (initial t).shape P.shape true d (bias p/d) (bias p) t a
      (latitude R) (longitude R)) := by
  have hw : 0 < width (bias p) t a :=
    lt_of_lt_of_le (by linarith only [hc.2,hd.2]) (width_lower hc.1 ht a)
  rw [← projected (bias p) t hR a hw]
  let x := coord (bias p) t a (latitude R) (longitude R)
  change m₀ * max 0 (width (bias p) t a * x) ≤ _
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw.le hx),mul_zero]
    exact le_max_left _ _
  have h₁ := channel_bound hp hq ht hR (initial t) a hx
  have h₂ := channel_bound hp hq ht hR P a hx
  have h₃ : m₀ * width (bias p) t a ≤
      (1-bias p/d)*(initial t).shape.ρ + bias p/d*width d t a*P.shape.ρ := by
    rw [actual_rho P h hd.1]
    linarith only [hr,mul_le_mul_of_nonneg_left (width_lower hc.1 ht a) (sub_nonneg.mpr hl.2)]
  rw [max_eq_right (mul_nonneg hw.le hx),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₃ hx).trans (le_trans ?_ (le_max_right _ _))
  rw [add_mul,mul_assoc _ (initial t).shape.ρ,mul_assoc _ P.shape.ρ]
  exact add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ((div_le_one hd.1).mpr hc.2)))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (div_nonneg hc.1 hd.1.le)
      ((sub_nonneg.mpr hd.2.le).trans (width_lower hd.1.le ht a))))

theorem surface_lower :
    m₀ * max (2*(bias p*Hats.height R)) (bias p*Hats.height R + |beam (bias p) t R|) ≤
      surface P d (bias p) t true true (latitude R) (longitude R) := by
  have u := add_le_add (branch hp hq ht hR P h hd hc hl hr true)
    (branch hp hq ht hR P h hd hc hl hr false)
  simp only [surface,density,sign,Bool.false_eq_true,if_true,if_false,
    one_mul,neg_one_mul,← mul_add] at u ⊢
  refine le_trans ?_ u
  apply mul_le_mul_of_nonneg_left _ hl.1
  generalize bias p * Hats.height R = z
  generalize beam (bias p) t R = w
  have a := le_max_right (0:ℝ) (z+w)
  have b := le_max_right (0:ℝ) (z+ -w)
  apply max_le
  · linarith only [a,b]
  rw [abs_eq_max_neg,add_max]
  exact max_le (a.trans (le_add_of_nonneg_right (le_max_left _ _)))
    (b.trans (le_add_of_nonneg_left (le_max_left _ _)))

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
