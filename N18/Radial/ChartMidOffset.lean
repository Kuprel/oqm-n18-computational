import N18.Radial.ChartMidTimes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

variable {k m : ℕ} (w : Site) (F : Factor k m) (dual : Bool) (t : ℚ)

theorem start_base :
    ((start (data w) F dual t).base:ℝ) = (split w F).base (t:ℝ) := by
  simp only [start,data,Fast.cache_ok]
  push_cast
  rw [cross_b w F,pair_b w F,mass_b w F]
  rw [Split.base]
  have ep : (split w F).p = (F.p:ℝ)/priceUnit := rfl
  rw [ep]
  norm_num [unit,priceUnit,qden]
  ring

theorem start_offset (i : Fin 88) :
    ((start (data w) F dual t).drift.get i:ℝ) =
      (split w F).offset dual total t i := by
  have ep : (split w F).p = (F.p:ℝ)/priceUnit := rfl
  have el : (split w F).l i = (F.l.get i:ℝ)/priceUnit := rfl
  have eq : qVec i = (split w F).q i := rfl
  cases dual <;>
    simp only [start,data,Fast.cache_ok,if_true,Bool.false_eq_true,if_false,Split.offset,
      Split.oriented,Pi.sub_apply] <;>
    push_cast <;>
    simp only [times_b w F,mass_b w F,times_total w F,q_eq,eq,ep,el] <;>
    norm_num [unit,priceUnit,qden,zden]

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
