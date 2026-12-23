import N18.Radial.ChartTinyArchRiseBase

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Floe Arch.Directed Credit

theorem amplify_nonneg {q : ℚ} {c : Values} (hq : 0 < q) (hc : ∀ i, 0 ≤ vector c i) (i : Axis) :
    0 ≤ vector (amplify q c) i := by
  rw [amplify_eq]
  exact mul_nonneg (Rat.cast_nonneg.mpr hq.le) (hc i)

theorem rate_factor (q : ℚ) (U : Cells) (c : Values) (i : Axis) :
    vector (contract U (amplify q c)) i = (q:ℝ)*vector (contract U c) i := by
  simp only [contract,amplify,vector_create,Native.sum_eq,Rat.cast_sum,entry_create,entry_face,
    Rat.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem account (q : ℚ) (U : Cells) (c : Values) (p : Arch.Directed.Pair) :
    Account q (p.funded (contract U c)) ((boost q p).funded (contract U (amplify q c))) := by
  have eq (w : Values) (i : Axis) :
      vector (Upfront.early (amplify q w) (contract U (amplify q c))) i =
        (q:ℝ)*vector (Upfront.early w (contract U c)) i := by
    simp only [Upfront.early,vector_create,entry_face,Rat.cast_add,mul_add]
    refine congrArg₂ (· + ·) (amplify_eq q w i) ?_
    split
    · exact rate_factor q U c i
    simp
  intro i
  refine le_of_eq ?_
  simp only [person,TinyNative.Delta.Directed.Pair.funded,boost]
  split <;> exact eq _ _

theorem late_factor (q : ℚ) (U : Cells) (c : Values) (i : Axis) :
    vector (Upfront.late (contract U (amplify q c))) i =
      (q:ℝ)*vector (Upfront.late (contract U c)) i := by
  simp only [Upfront.late,vector_create,entry_face]
  split
  · simp
  exact rate_factor q U c i

theorem funded {q : ℚ} (hq : 0 < q) (Q : Scenario) (p : Arch.Directed.Pair) (U : Cells) (c : Values) :
    remainder (Upfront.late (contract U c))
      (fees q (net Q (p.funded (contract U (amplify q c))))) =
    fees q (remainder (contract U (amplify q c)) (net Q p)) := by
  rw [← funded_split]
  funext x
  rw [fees,remainder,fees,remainder,sub_div]
  congr 1
  rw [bill,bill,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [late_factor]
  field_simp [(Rat.cast_pos.mpr hq : (0:ℝ)<q).ne']

theorem lengthen_adjust (q : ℚ) (bs : List Block) (p : Values) :
    (lengthen q bs).map (Reserve.adjust p) = lengthen q (bs.map (Reserve.adjust p)) := by
  rw [lengthen,lengthen,List.map_map,List.map_map]
  rfl

theorem ordered (q : ℚ) (bs : List Block) :
    checkBlocks (lengthen q bs) = checkBlocks bs := by
  simp only [lengthen,checkBlocks,List.all_map]
  rfl

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
