import N18.Radial.ChartLatitudeScalePanel
import N18.Radial.ChartLatitudeScaleData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open N18.Radial.TinyNative.Delta.Vary

theorem intercept_bound {a v m l : ℚ} {C : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hl : 0 ≤ l) (hc : C ∈ Icc 0 (m:ℝ)) (y : ℝ) :
    (N18.Radial.TinyNative.Delta.Vary.residual m a v l : ℝ) + a * (y-l-C*lossRate m a v l) ≤ a*y+C*v := by
  have h₁ : (0:ℝ) < a := Rat.cast_pos.mpr ha
  have h₂ : (0:ℝ) < m := Rat.cast_pos.mpr hm
  have h₃ : (0:ℝ) ≤ l := Rat.cast_nonneg.mpr hl
  have hr : (0:ℝ) ≤ (lossRate m a v l:ℝ) := by
    exact Rat.cast_nonneg.mpr (le_max_left ..)
  have hx : -(v:ℝ)/a - l/m ≤ (lossRate m a v l:ℝ) := by
    rw [lossRate,Rat.cast_max,Rat.cast_sub,Rat.cast_div,Rat.cast_div,Rat.cast_neg]
    exact le_max_right .. 
  have hx' : -(v:ℝ)*m-l*a ≤ lossRate m a v l * (a:ℝ) * m := by
    field_simp at hx
    linarith only [hx]
  rw [N18.Radial.TinyNative.Delta.Vary.residual,Rat.cast_max,Rat.cast_zero,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_min,Rat.cast_zero,
    ← le_sub_iff_add_le]
  refine max_le ?_ ?_
  · apply nonneg_of_mul_nonneg_right _ h₂
    linarith only [mul_le_mul_of_nonneg_left hx' hc.1,
      mul_nonneg (sub_nonneg.mpr hc.2) (mul_nonneg h₁.le h₃)]
  have hd := mul_le_mul_of_nonneg_left (min_le_left (v:ℝ) 0) hc.1
  have hj := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2) (min_le_right (v:ℝ) 0)
  linarith only [hd,hj,mul_nonneg (mul_nonneg h₁.le hc.1) hr]

theorem north_bound {a b d : ℚ} {y w : ℝ} (hb : 0 ≤ b)
    (hd : d ≤ a + min a b) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    (northRate a d : ℝ)*y ≤ ramps a b w y - d*w := by
  have hd' : (d:ℝ) ≤ a + min (a:ℝ) b := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_right (min_le_right (a:ℝ) (b:ℝ)) (le_max_left (0:ℝ) (w-y))
  rw [northRate,Rat.cast_min,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
    ramps,max_eq_right (add_nonneg hy hw)]
  rcases le_total (d:ℝ) a with h|h
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left (a:ℝ) (2*a-d)) hy,
      mul_le_mul_of_nonneg_right h hw,mul_nonneg (Rat.cast_nonneg.mpr hb) (le_max_left (0:ℝ) (w-y))]
  have hq := support_le (c:=1) (z:=w) (y:=y) zero_lt_one
    (by simpa only [mul_one] using h : (a:ℝ)*1 ≤ d)
    (by simpa only [mul_one] using hd' : (d:ℝ) ≤ ((a:ℝ)+min (a:ℝ) b)*1)
  simp only [div_one,one_mul] at hq
  linarith only [mul_le_mul_of_nonneg_right (min_le_right (a:ℝ) (2*a-d)) hy,hm,hq]

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
