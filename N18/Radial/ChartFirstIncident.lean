import N18.Radial.ChartFirstNeighborhood
import N18.Radial.ChartFirstDenseCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


theorem atSide_sum {k : ℕ} (f : Fin k → ℝ) (g : Fin (k+1) → ℝ) (b : Bool) :
    (∑ j : Fin (k+1), atSide 0 f j b * g j) =
      ∑ i : Fin k, f i * g (Layout.place i b) := by
  cases b
  · rw [Fin.sum_univ_castSucc]
    simp [atSide,Layout.place]
  · rw [Fin.sum_univ_succ]
    simp [atSide,Layout.place]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem tensor {α : Type} [AddCommMonoid α] (f : Cell r c → α) :
    (∑ x, f x) = ∑ g : Fast.Pair, ∑ i : Fin 13, ∑ j : Fin (r i), ∑ k : Fin c,
      f (g,⟨i,j⟩,k) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]

variable (L : Layout)

theorem atCorner_sum (f : L.Cells → ℝ) (g : L.Sites → ℝ) (u v : Bool) :
    (∑ p : L.Sites, atCorner 0 f p u v * g p) =
      ∑ x : L.Cells, f x * g (L.location x u v) := by
  rw [tensor (r:=fun i => L.rows i + 1) (c:=L.cols+1),tensor (r:=L.rows) (c:=L.cols)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [atCorner,atSide_sum]
  rw [sum_comm]
  simp only [atSide_sum,Layout.location]

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
