import N18.Radial.ChartTinyArchFoamAngle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Skewed
open Finset Arch.Orbit Cap.FastCheck

def sheltered (v : ℚ) (X : Table) := Interior X.1.1 ∧
  ∀ k : Fin 22, (Foam.upperKey k ∨ Foam.lowerKey k) → 0 < baseWeight k X → (radius v k:ℝ) ≤ - Phase.x X.1.1

def rule (v : ℚ) (K : Bank.Rates) (i j : Axis) :=
  if Foam.joined i.1 j.1 then mild v K i j else averaged K i j

theorem bounded {v : ℚ} (r : ℝ) (ps : List Patch) {X Y : Table} (hx : sheltered v X) (hy : sheltered v Y) :
    link (Bank.both r ps) mark (X,Y) ≤ link (rule v (Bank.both r ps)) mark (X,Y) := by
  rw [group,group]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  by_cases hj : Foam.joined k l = true
  · have f : (Foam.upperKey k ∨ Foam.lowerKey k) ∧ (Foam.upperKey l ∨ Foam.lowerKey l) := by
      simp [Foam.upperKey,Foam.lowerKey,Foam.joined] at hj ⊢
      tauto
    rcases (weight_nn k X).eq_or_lt with e|e
    · simp [← e]
    rcases (weight_nn l Y).eq_or_lt with d|d
    · simp [← d]
    simp only [rule,hj,if_true]
    exact mul_le_mul_of_nonneg_left (angled v r ps k l hx.1 hy.1 (hx.2 k f.1 e) (hy.2 l f.2 d))
      (mul_nonneg e.le d.le)
  simp only [rule,hj]
  exact mul_le_mul_of_nonneg_left (Arch.Orbit.angular r ps k l _ _)
    (mul_nonneg (weight_nn k X) (weight_nn l Y))

theorem rule_nn {v : ℚ} {K : Bank.Rates} (h : ∀ i j, 0 ≤ K i j) (i j : Axis) :
    0 ≤ rule v K i j := by
  rw [rule]
  split
  · exact (h _ _).trans (le_max_left _ _)
  exact averaged_nn h i j

end Skewed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
