import N18.Radial.ChartTinyShieldMean

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Real


def first (z : ℝ) := Hats.hat 0 (51/1000) (19/200) z

theorem first_price (R : Frame) :
    first (Hats.height R) / 8 ≤ price * NorthSize.weight R ∧
    first (Hats.height R) / 2 ≤ price * NorthSize.weight R + 3/8*roof (Hats.height R) := by
  rw [NorthSize.weight_formula]
  generalize h : Hats.height R = z
  have hz : 0 ≤ z := h ▸ abs_nonneg _
  norm_num [first,price,roof,Hats.hat,Hats.rise,Hats.ramp,sub_zero,max_eq_left hz]
  rcases le_total z (51/1000) with e|e
  · have g : z ≤ 969/12400 := by linarith only [e]
    have hq : z ≤ 19/200 := by linarith only [e]
    rw [min_eq_left hq,max_eq_right (sub_nonpos.mpr e),max_eq_right (sub_nonpos.mpr g),
      max_eq_right (sub_nonpos.mpr hq)]
    constructor <;> linarith only
  rw [max_eq_left (sub_nonneg.mpr e)]
  rcases le_total z (969/12400) with g|g
  · have hq : z ≤ 19/200 := by linarith only [g]
    rw [min_eq_left hq,max_eq_right (sub_nonpos.mpr g),max_eq_right (sub_nonpos.mpr hq)]
    constructor <;> linarith only [e]
  rw [max_eq_left (sub_nonneg.mpr g)]
  rcases le_total z (19/200) with hq|hq
  · rw [min_eq_left hq,max_eq_right (sub_nonpos.mpr hq)]
    constructor <;> linarith only [g]
  rw [min_eq_right hq,max_eq_left (sub_nonneg.mpr hq)]
  constructor <;> linarith only

theorem segment {h v x w g : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    (h1 : h/8 ≤ v) (h2 : h/2 ≤ v+3/8*w)
    (hx : x ≤ 1/2) (hg : max 0 (x-1/8) ≤ g) : h*x ≤ v+w*g := by
  have e := mul_le_mul_of_nonneg_left hg hw
  rcases le_total x (1/8) with h₀|h₀
  · rw [max_eq_left (sub_nonpos.mpr h₀)] at e
    linarith only [h1,e,mul_le_mul_of_nonneg_left h₀ hh]
  rw [max_eq_right (sub_nonneg.mpr h₀)] at e
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h₀),e]

theorem first_ok {R : Frame} (hR : Interior R) (i : Slot) :
    Cap.mid (1,i) (northTag R) ≤ price * NorthSize.weight R +
      roof (Hats.height R)*shield i.2 (longitude R) := by
  rw [northTag,Cap.mid_eq _ _ _ hR,← longitude_eq]
  have e : Bank.hat 1 true true (Hats.height R) = first (Hats.height R) := by
    norm_num [Bank.hat,catalogue,first]
  rw [e]
  exact segment (Hats.hat_range (by constructor <;> norm_num) _).1
    (Hats.hat_range roof_knots _).1 (first_price R).1 (first_price R).2
    (Cap.shape_le _ (Cap.cos_bound _)) (shield_bounds _ _)

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
