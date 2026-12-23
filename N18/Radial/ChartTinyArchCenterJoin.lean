import N18.Radial.ChartTinyArchCenterPick

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank
open Finset

theorem combine_center {m D w u q r b : Axis → ℝ} {t x e : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ e) (eq : ∑ i, u i * m i = x)
    (hq : ∑ i, q i * m i ≤ 27/2000)
    (hr : (∑ i, r i)*t^2 + 2*t*e*(27/2000) + (x-t)^2 ≤ t^2)
    (h : ∀ i, D i*m i^2 + 2*t*(u i-e*q i)*m i ≤ w i*b i + r i*t^2) :
    (∑ i, D i*m i^2) + x^2 ≤ ∑ i, w i*b i := by
  have g := sum_le_sum (s := (Finset.univ : Finset Axis)) (fun i _ => h i)
  have hx : (∑ i, 2*t*(u i-e*q i)*m i) =
      2*t*x-2*t*e*(∑ i, q i * m i) := by
    have hz : (∑ i, 2*t*(u i-e*q i)*m i) =
        2*t*(∑ i, u i*m i) - 2*t*e*(∑ i, q i*m i) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hz,eq]
  rw [sum_add_distrib,sum_add_distrib,hx,← sum_mul] at g
  linarith only [g,hr,
    mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) he)]


end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
