import N18.Radial.ChartTinyArchOrbitRule

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


def baseWeight (k : Fin 22) (X : Table) :=
  if (X.1.2,X.2) = ((catalogue k).straight,(catalogue k).positive) then
    (catalogue k).node.weight (zed X.1.1) else 0

theorem weight_nn (k : Fin 22) (X : Table) : 0 ≤ baseWeight k X := by
  rw [baseWeight]
  split
  · exact (Node.range _ (node_valid _) _).1
  exact le_rfl

theorem mark_eq (k : Fin 22) (i : Phase.Slot) (X : Table) :
    mark (k,i) X = baseWeight k X * Phase.slot X.1.1 i := by
  unfold mark feature columnValue baseWeight
  dsimp only
  split
  · rfl
  rw [zero_mul]

theorem group (K : Bank.Rates) (X Y : Table) :
    link K mark (X,Y) =
      ∑ k, ∑ l, (baseWeight k X * baseWeight l Y) *
        Phase.tensor X.1.1 Y.1.1 (fun i j => K (k,i) (l,j)) := by
  have expand (v : Axis → ℝ) : (∑ i, v i) = ∑ k : Fin 22, ∑ i : Phase.Slot, v (k,i) :=
    Fintype.sum_prod_type _
  simp only [link,expand,mark_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [Phase.tensor,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem link_le (r : ℝ) (ps : List Patch) (X Y : Table) :
    link (Bank.both r ps) mark (X,Y) ≤ link (averaged (Bank.both r ps)) mark (X,Y) := by
  rw [group,group]
  exact sum_le_sum fun k _ => sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (angular r ps k l _ _)
      (mul_nonneg (weight_nn k X) (weight_nn l Y))

end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
