import N18.Radial.MeshTiles

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Finset N18.Interpolation.LabelLaw.Ball.Offers

structure Corners (J K : Type) where
  point : J → Corner
  kind : J → Bool × Bool
  index : J → K

namespace Corners

variable {J K : Type} [Fintype J] [DecidableEq K] (A : Corners J K)

def basis (j : J) :=
  columnValue (A.kind j).1 (A.kind j).2 (A.point j).coeff

def fibre (k : K) := univ.filter (fun j => A.index j = k)

def portion (k : K) (x : Table) := ∑ j ∈ A.fibre k, A.basis j x

def capAt (k : K) := ∑ j ∈ A.fibre k, (A.point j).limit

omit [Fintype J] [DecidableEq K] in
theorem basis_int (j : J) : Integrable (A.basis j) tableLaw :=
  column_integrable _ _ (A.point j).coeff_int

omit [Fintype J] [DecidableEq K] in
theorem basis_nn (j : J) (x : Table) : 0 ≤ A.basis j x := by
  unfold basis columnValue
  split
  · exact ((A.point j).coeff_range _).1
  · exact le_rfl

theorem portion_nn (k : K) (x : Table) : 0 ≤ A.portion k x :=
  sum_nonneg fun j _ => A.basis_nn j x

theorem portion_int (k : K) : Integrable (A.portion k) tableLaw :=
  integrable_finsetSum _ fun j _ => A.basis_int j

theorem capacity (k : K) : (∫ x, A.portion k x ∂tableLaw) ≤ A.capAt k := by
  unfold portion capAt
  rw [integral_finsetSum _ fun j _ => A.basis_int j]
  exact sum_le_sum fun j _ => (A.point j).column_mean _ _

def combine (W : K → ℝ) (h : ∀ k, 0 < W k) (hu : ∀ k, A.capAt k ≤ W k) : Weights K where
  f := A.portion
  upper := W
  pos := h
  int := A.portion_int
  nn := A.portion_nn
  capacity k := (A.capacity k).trans (hu k)

theorem eval [Fintype K] {W : K → ℝ} (h : ∀ k, 0 < W k) (hu : ∀ k, A.capAt k ≤ W k)
    (V : K → ℝ) (x : Table) :
    (A.combine W h hu).evaluate V x = ∑ j, A.basis j x * (V (A.index j)/W (A.index j)) := by
  simp only [Weights.evaluate,combine,portion,fibre,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp

end Corners
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
