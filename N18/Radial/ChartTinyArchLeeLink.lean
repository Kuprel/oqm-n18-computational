import N18.Radial.ChartTinyArchLeeTensor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Downwind
open Finset Arch.Orbit Cap.FastCheck

def sheltered (X : Table) :=
  ∀ k : Fin 22, (Lee.upperKey k ∨ Lee.lowerKey k) → 0 < baseWeight k X → Phase.x X.1.1 ≤ 0

def rule (K : Bank.Rates) (i j : Axis) :=
  if Lee.joined i.1 j.1 then mild K i j else averaged K i j

theorem bounded (r : ℝ) (ps : List Patch) {X Y : Table} (hx : sheltered X) (hy : sheltered Y) :
    link (Bank.both r ps) mark (X,Y) ≤ link (rule (Bank.both r ps)) mark (X,Y) := by
  rw [group,group]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  by_cases hj : Lee.joined k l = true
  · have f : (Lee.upperKey k ∨ Lee.lowerKey k) ∧ (Lee.upperKey l ∨ Lee.lowerKey l) := by
      simp [Lee.upperKey,Lee.lowerKey,Lee.joined] at hj ⊢
      tauto
    rcases (weight_nn k X).eq_or_lt with e|e
    · simp [← e]
    rcases (weight_nn l Y).eq_or_lt with d|d
    · simp [← d]
    simp only [rule,hj,if_true]
    exact mul_le_mul_of_nonneg_left (angled r ps k l (hx k f.1 e) (hy l f.2 d))
      (mul_nonneg e.le d.le)
  simp only [rule,hj]
  exact mul_le_mul_of_nonneg_left (Arch.Orbit.angular r ps k l _ _)
    (mul_nonneg (weight_nn k X) (weight_nn l Y))

theorem rule_nn {K : Bank.Rates} (h : ∀ i j, 0 ≤ K i j) (i j : Axis) :
    0 ≤ rule K i j := by
  rw [rule]
  split
  · exact (h _ _).trans (le_max_left _ _)
  exact averaged_nn h i j

theorem link_mono {K H : Bank.Rates} (hu : ∀ i j, K i j ≤ H i j) (X Y : Table) :
    link K mark (X,Y) ≤ link H mark (X,Y) := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hu i j) (mark_nn i X)) (mark_nn j Y)

theorem bound_price {K : Bank.Rates} {U W : Cells}
    (h : ∀ i j, K i j ≤ actual U i j) (m : ∀ i j, averaged K i j ≤ actual W i j) (i j : Axis) :
    rule K i j ≤ actual (Lee.board U W).read i j := by
  simp only [rule,Lee.board,TinyNative.Index.read,Pole.Native.get_eq,actual]
  split
  · simp only [mild,roof,Lee.special,Rat.cast_max,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
    exact max_le_max (h _ _) (div_le_div_of_nonneg_right (add_le_add (h _ _) (h _ _)) (by norm_num))
  exact m i j

end Downwind
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
