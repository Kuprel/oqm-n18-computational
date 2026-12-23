import N18.Radial.ChartCorners

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

def heightWeight (i : Fin 13) (j : Fin (L.rows i + 1)) :=
  (if 0 < j.val then L.core i j.val + L.offset i j.val else 0) +
  (if j.val < L.rows i then L.core i j.val - L.offset i j.val else 0)

def divisor (k : Fin (L.cols+1)) : ℕ :=
  L.cols * (if k.val = 0 ∨ k.val = L.cols then 2 else 1)

theorem positive (k : Fin (L.cols + 1)) : 0 < L.divisor k := by
  unfold divisor
  exact Nat.mul_pos L.cp (by split <;> decide)

theorem column (k : Fin (L.cols+1)) :
    (∑ d : Bool, if accepted k d then 1/(2*(L.cols:ℝ)) else 0) = 1 / L.divisor k := by
  have p := L.cp
  have q : k.val ≤ L.cols := Nat.le_of_lt_succ k.isLt
  simp only [Fintype.sum_bool,accepted,if_true,Bool.false_eq_true,if_false,decide_eq_true_eq,divisor]
  split_ifs <;> first | omega | (push_cast; ring)

theorem area (k : L.Sites) :
    L.grid.corners.capAt k = L.heightWeight k.2.1.1 k.2.1.2 / L.divisor k.2.2 := by
  have r := L.sum_orientations k
    (fun f => L.side k.2.1.1 k.2.1.2.val f.1 * (1/(2*(L.cols:ℝ))))
    (by intro v b d h; rw [L.vertex_value,h])
  rw [r,L.masked k (L.side k.2.1.1 k.2.1.2.val) (fun _ => 1/(2*(L.cols:ℝ))),
    L.column,mul_one_div]
  simp only [Fintype.sum_bool,accepted,side,if_true,Bool.false_eq_true,if_false,
    decide_eq_true_eq,heightWeight]

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
