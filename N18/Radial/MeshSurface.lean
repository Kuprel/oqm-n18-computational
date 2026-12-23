import N18.Radial.MeshLeg

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Hats

def meanRise (l m : ℝ) :=
  if l=m then 1-l else 1 - (cos (l*span)-cos (m*span))/(span*(m-l))

def area (l m r : ℝ) := meanRise l m - meanRise m r

theorem rise_integral {l m : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..span, rise l m (t/span)*cos t) = meanRise l m := by
  by_cases e : l=m
  · simp only [meanRise,rise,if_pos e]
    rw [intervalIntegral.integral_const_mul,integral_cos,sin_zero,
      show sin span = 1 from sin_pi_div_two,sub_zero,mul_one]
  have eq (t : ℝ) : rise l m (t/span)*cos t = (leg l t - leg m t)/(m-l) := by
    simp only [rise,if_neg e,leg,div_mul_eq_mul_div,sub_mul]
  simp_rw [eq]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((leg_cont l).intervalIntegrable _ _) ((leg_cont m).intervalIntegrable _ _),
    leg_integral hl,leg_integral hm,meanRise,if_neg e]
  have h := span_pos.ne'
  have h' := sub_ne_zero.mpr (Ne.symm e)
  field_simp
  ring

def along (l m r t : ℝ) := hat l m r (t/span)

theorem along_cont (l m r : ℝ) : Continuous (along l m r) :=
  (hat_cont _ _ _).comp (continuous_id.div_const _)

theorem along_integral {l m r : ℝ} (h : Knots l m r) :
    (∫ t in (0:ℝ)..span, along l m r t * cos t) = area l m r := by
  have hi (a b : ℝ) : IntervalIntegrable (fun t => rise a b (t/span)*cos t) volume 0 span :=
    (((rise_cont a b).comp (continuous_id.div_const span)).mul continuous_cos).intervalIntegrable _ _
  have hm : m ∈ Icc (0:ℝ) 1 := ⟨h.left.trans h.mid,h.mid'.trans h.right⟩
  simp only [along,hat,sub_mul]
  rw [intervalIntegral.integral_sub (hi l m) (hi m r),
    rise_integral ⟨h.left,h.mid.trans hm.2⟩ hm,
    rise_integral hm ⟨hm.1.trans h.mid',h.right⟩]
  rfl

theorem basis_integral {l m r a b c : ℝ} (h : Knots l m r) (k : Knots a b c) :
    (∫ R, along l m r (latitude R) * across a b c (longitude R) ∂uniform) =
      area l m r * ((c-a)/2) := by
  have hb (u : ℝ) : |along l m r u| ≤ 1 := by
    rw [along,abs_of_nonneg (hat_range h _).1]
    exact (hat_range h _).2
  rw [rectangle_mean k (along_cont _ _ _) hb,← show span = π/2 from rfl,along_integral h]

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
