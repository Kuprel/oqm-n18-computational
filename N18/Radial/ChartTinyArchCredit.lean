import N18.Radial.ChartTinyArchFastRows
import N18.Radial.ChartTinyDeltaReserve

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

theorem clear_cost {r x a b m c : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (ha : m-c ≤ a) (h : a*a ≤ r*b) :
    2*x*(m-c)-b ≤ r*x^2 := by
  have h₀ : 2*x*(m-c)-b ≤ 2*x*a-b :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left ha (by positivity)) _
  refine h₀.trans (le_of_mul_le_mul_left ?_ hr)
  linarith only [h,sq_nonneg (a-r*x)]

theorem clear_band {r x p z d m b c a e : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hp : p ≤ x) (hz : x < z)
    (ha : m-c ≤ a) (he : m+d*(z-p)-c ≤ e)
    (h₀ : a*a ≤ r*b)
    (h₁ : a*e ≤ r*(b+p*(d*(z-p))))
    (h₂ : e*e ≤ r*(b+(z+p)*(d*(z-p)))) :
    2*x*(m-c)-b+d*(x-p)^2 ≤ r*x^2 := by
  have h₃ : 0 < z-p := sub_pos.mpr (hp.trans_lt hz)
  have h₄ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.le)
  have h₅ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp)
  have hl : (m+d*(x-p)-c)*(z-p) ≤ (z-x)*a+(x-p)*e := by
    linarith only [h₄,h₅]
  have ht : ((z-x)*a+(x-p)*e)*((z-x)*a+(x-p)*e) ≤
      r*((b+(x+p)*(d*(x-p)))*(z-p)^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (z-x)),
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hp)),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (x-p))]
  have hs := clear_cost (m := (m+d*(x-p))*(z-p)) (c := c*(z-p)) hr
    (mul_nonneg hx h₃.le) (by rw [← sub_mul]; exact hl) ht
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h₃)
  linarith only [hs]

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
