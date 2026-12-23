import N18.Radial.ChartTinyArchFoamWeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Skewed
open Finset

def roof (p a b : ℝ) := max a (((1+p)*a+(1-p)*b)/2)

theorem side {R S : Frame} {p : ℝ} (h : p ≤ Phase.x R * Phase.x S) (a b : ℝ) :
    Phase.tensor R S (fun i j => if i.1 = j.1 then a else b) ≤
      Phase.tensor R S (fun _ _ => roof p a b) := by
  have m (T : Frame) : |Phase.x T| ≤ 1 := by
    rw [← longitude_eq]; exact Real.abs_cos_le_one _
  have k : Phase.x R * Phase.x S ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul (m R) (m S) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [Phase.tensor_left R S (fun s t => if s = t then a else b),
    Phase.tensor_right R S (fun _ _ => roof p a b)]
  simp only [Phase.average,← sum_mul,← mul_sum,Phase.widths_one,one_mul]
  simp [Phase.sideWeight,roof]
  rcases le_total a b with e|e
  · right; linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  left; linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr e)]


theorem average_mono {R S : Frame} (p q : Fin 3 → Fin 3 → ℝ) (h : ∀ i j, p i j ≤ q i j) :
    Phase.average R S p ≤ Phase.average R S q :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j)
    (mul_nonneg (Phase.width_nn R i) (Phase.width_nn S j))

theorem average_const (R S : Frame) (t : ℝ) :
    Phase.average R S (fun _ _ => t) = t := by
  simp only [Phase.average,← sum_mul,← mul_sum,Phase.widths_one,one_mul]

theorem average_lower (R S : Frame) (r s : ℚ) (a b : ℝ) :
    roof (shade r R * shade s S) a b ≤
      Phase.average R S (fun i j => roof (w r i * w s j) a b) := by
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
  exact max_le ((average_const R S a).symm.trans_le
    (average_mono _ _ fun _ _ => le_max_left ..))
    (g.symm.trans_le (average_mono _ _ fun _ _ => le_max_right ..))

end Skewed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
