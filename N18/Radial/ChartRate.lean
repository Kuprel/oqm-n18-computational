import N18.Radial.ChartCurvature

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


theorem linear_bound {x y : Point} (hx : x ∈ cube Pair) (hy : y ∈ cube Pair) (u : Point) :
    linear u (y-x) ≤ ∑ i, |u i| := by
  apply sum_le_sum
  intro i _
  have b : |y i-x i| ≤ 1 := abs_le.mpr
    ⟨by linarith only [show 0 ≤ y i from hy.1 i,show x i ≤ 1 from hx.2 i],
     by linarith only [show 0 ≤ x i from hx.1 i,show y i ≤ 1 from hy.2 i]⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) b

def rateBound (r : ℝ) (F : Jet) := ∀ z ∈ cube Pair, (∑ i, |F.grad z i|) ≤ r

theorem Jet.Smooth.range {F : Jet} (h : F.Smooth) {x y : Point}
    (hx : x ∈ cube Pair) (hy : y ∈ cube Pair) {r : ℝ} (hr : rateBound r F) :
    F.val y - F.val x ≤ r := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun s => F.val (line x y s))
    (fun s => linear (F.grad (line x y s)) (y-x)) zero_lt_one
    (fun s hs => (h x hx y hy s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (h x hx y hy s (Ioo_subset_Icc_self hs)).1)
  simp only [line_right,line_left,sub_zero,div_one] at e
  rw [← e]
  exact (linear_bound hx hy _).trans (hr _ (in_cube hx hy (Ioo_subset_Icc_self ht)))

theorem Branch.range {f : Point → ℝ} {r : ℝ} (h : Branch f (rateBound r))
    {x y : Point} (hx : x ∈ cube Pair) (hy : y ∈ cube Pair) : f y - f x ≤ r := by
  obtain ⟨F,a,b,c,d⟩ := h y hy
  rw [b]
  exact (sub_le_sub_left (c x hx) _).trans (a.range hx hy d)

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
