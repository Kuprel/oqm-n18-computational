import N18.Radial.ChartBranchChoice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


namespace Enclosure
variable {E T : Enclosure} {F G : Jet} {x : Point}


open Finset

def bound (X : Interval) := max 0 (max (-X.a) X.b)

theorem bound_ok {X : Interval} {y : ℝ} (h : X.Holds y) : |y| ≤ real (bound X) := by
  rw [bound,real_max,real_max,real_neg]
  exact le_max_of_le_right (abs_le.mpr
    ⟨(neg_le.mp (le_max_left _ _)).trans (by simpa using h.1),h.2.trans (le_max_right _ _)⟩)

def upper (E : Enclosure) (i j : Pair) :=
  if i=j then max 0 (-(E.h i i).a) else bound (E.h i j)

def room (E : Enclosure) : Hessian := fun i j => real (E.upper i j)

def limit (E : Enclosure) := ∑ i, bound (E.g i)

theorem room_nn (E : Enclosure) (i j : Pair) : 0 ≤ E.room i j := by
  apply real_zero.ge.trans
  apply real_le
  unfold upper
  split <;> exact le_max_left _ _

theorem Holds.diagonal (h : E.Holds F x) (i : Pair) :
    -E.room i i ≤ F.hess x i i := by
  simp only [room,upper,if_true,real_max,real_neg]
  exact (neg_le.mp (le_max_right _ _)).trans (by simpa using (h.h i i).1)

theorem Holds.full (h : E.Holds F x) : enclosure E.room (F.hess x) := by
  refine ⟨h.diagonal,?_⟩
  intro i j e
  rw [room,upper,if_neg e]
  exact bound_ok (h.h i j)

theorem Contains.rate (h : E.Contains F) : rateBound (real E.limit) F := by
  intro z hz
  rw [limit,Pay.real_sum]
  exact sum_le_sum fun i _ => bound_ok ((h _ hz).g i)

end Enclosure
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
