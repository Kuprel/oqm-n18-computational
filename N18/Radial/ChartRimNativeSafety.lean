import N18.Radial.ChartRimClosure
import N18.Radial.ChartRimNativeBoard
import N18.Radial.ChartTinyNativeVerdict

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap Pole

open Pole.Native
namespace FastCheck
open Cap.FastCheck

theorem allowed_ok {U : Cells} (h : TinyNative.Rim.allowed Pole.Native.table U = true) :
    (∀ i j, actual U i j = actual U j i) ∧ symm (actual U) ∧ bound (actual U) := by
  have v (i j : Axis) := of_decide_eq_true (all_axis (all_axis h i) j)
  refine ⟨fun i j => congrArg Rat.cast (v i j).1,fun i j => congrArg Rat.cast (v i j).2.1,?_⟩
  intro i j hj
  have u := (v i j).2.2 hj
  unfold actual elevation limit
  unfold Pole.Native.table Pole.Native.node at u
  split_ifs at u ⊢ <;> exact_mod_cast u

end FastCheck

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
