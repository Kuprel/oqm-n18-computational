import N18.Radial.ChartBranch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


def diagonalBound (K : Point) (F : Jet) :=
  ∀ z ∈ cube Pair, ∀ i, -K i ≤ F.hess z i i

def axis (i : Pair) (z : Point) (t : ℝ) : Point := fun j => if j=i then t else z j

theorem axis_mem (i : Pair) {z : Point} (hz : z ∈ cube Pair)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : axis i z t ∈ cube Pair := by
  constructor
  · intro j
    change 0 ≤ if j=i then t else z j
    split
    · exact ht.1
    · exact hz.1 j
  · intro j
    change (if j=i then t else z j) ≤ 1
    split
    · exact ht.2
    · exact hz.2 j

theorem axis_line (i : Pair) (z : Point) (t : ℝ) :
    line (axis i z 0) (axis i z 1) t = axis i z t := by
  ext j
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis]
  split <;> ring

theorem quadratic_axis (H : Hessian) (i : Pair) (z : Point) :
    quadratic H (axis i z 1-axis i z 0) = H i i := by
  have e : axis i z 1-axis i z 0 = fun j => if j=i then 1 else 0 := by
    ext j
    simp only [axis,Pi.sub_apply]
    split <;> ring
  rw [e]
  simp [quadratic,mul_ite]

theorem Branch.axis {f : Point → ℝ} {K : Point} (hf : Branch f (diagonalBound K))
    (i : Pair) {z : Point} (hz : z ∈ cube Pair) :
    Chord.Support (fun t => f (Box.axis i z t)) (K i) 0 1 := by
  have u := hf.support (axis_mem i hz (left_mem_Icc.mpr zero_le_one))
    (axis_mem i hz (right_mem_Icc.mpr zero_le_one)) (r := K i)
    (fun F h x hx => by rw [quadratic_axis]; exact h _ hx _)
  simpa only [axis_line] using u

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
