import N18.Radial.ChartTinyArchShoreWeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace ShoreBound
open Finset

def shade (r : ℚ) (R : Frame) := ∑ i : Fin 3, Phase.widths R i * w r i

theorem shade_nn {r : ℚ} (hr : 0 ≤ r) (R : Frame) : 0 ≤ shade r R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Phase.width_nn R j) (Rat.cast_nonneg.mpr (weight_ok hr j).1)

theorem shade_le {R : Frame} {r : ℚ} (h : Interior R)
    (hr : 0 ≤ r) (hx : (r:ℝ) ≤ - Phase.x R) : shade r R ≤ - Phase.x R := by
  have u : Phase.x R^2 + Phase.y R^2 = 1 := by
    have hh := abs_lt.mp (show |zed R| < 1 from h.height.2)
    have ha : 0 < 1-zed R^2 := by nlinarith only [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
    have e : east R ^ 2 + north R ^ 2 = 1-zed R ^ 2 := by linarith only [sq_sample R]
    rw [Phase.x,Phase.y,mul_pow,mul_pow,← mul_add,e,Phase.slope,div_pow,
      Real.sq_sqrt ha.le,div_mul_cancel₀ _ ha.ne']
    split <;> norm_num
  rw [shade,Phase.regular u]
  have m : -Phase.x R ≤ 1 := by
    rw [← longitude_eq]
    exact neg_le_abs _ |>.trans (Real.abs_cos_le_one _)
  convert limit hr hx m using 1
  norm_num [Fin.sum_univ_succ]
  ring

theorem average_lower (R S : Frame) (r s : ℚ) (a b : ℝ) :
    Skewed.roof (shade r R * shade s S) a b ≤
      Phase.average R S (fun i j => Skewed.roof (w r i * w s j) a b) := by
  let h (y : ℝ) := ((1+y)*a+(1-y)*b)/2
  have g : Phase.average R S (fun i j => h (w r i * w s j)) = h (shade r R * shade s S) := by
    have e (i j : Fin 3) :
        Phase.widths R i * Phase.widths S j * h (w r i * w s j) =
        (a+b)/2 * (Phase.widths R i * Phase.widths S j) +
        (a-b)/2 * ((Phase.widths R i * w r i) * (Phase.widths S j * w s j)) := by
      unfold h
      ring
    simp only [Phase.average,e,sum_add_distrib,← mul_sum,Phase.widths_one,mul_one]
    unfold h shade
    rw [← sum_mul]
    ring
  exact max_le ((Skewed.average_const R S a).symm.trans_le
    (Skewed.average_mono _ _ fun _ _ => le_max_left ..))
    (g.symm.trans_le (Skewed.average_mono _ _ fun _ _ => le_max_right ..))

end ShoreBound

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
