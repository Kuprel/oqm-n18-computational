import N18.Radial.ChartLatitudeMeridianMintRun
import N18.Radial.ChartLatitudeMeridianBudget
import N18.Radial.ChartTinyDeltaCurrentScale

namespace N18.Radial.TinyNative.Delta.Meridian.Mint
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_eq)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem unit_pos : 0 < (unit:ℚ) := by norm_num [unit]

theorem add_eq (f : Axis → Int) :
    (addUp f:ℚ) = TinyNative.sum (fun j => (f j:ℚ)) := by
  simp only [addUp,TinyNative.sum,TinyNative.total,Int.cast_list_sum,List.map_map,
    Function.comp_def,slots,TinyNative.bySlot,Int.cast_add]

theorem d_pos (t : Vec) (U : Cells) : 0 < ((prepare t U).d:ℚ) := by
  simp only [prepare]
  exact Nat.cast_pos.mpr (Current.common_pos _)

theorem n_pos (m : Axis → ℚ) : 0 < ((funds m).n:ℚ) := by
  simp only [funds]
  exact Nat.cast_pos.mpr (Current.common_pos _)

theorem kernel (t : Vec) (U : Cells) (i j : Axis) :
    (((prepare t U).a.get i).get j:ℚ) = U i j * (prepare t U).d := by
  simp only [prepare,Current.grid,get_eq]
  refine Current.put_eq ?_
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,Current.axes_mem i,List.mem_map.mpr ⟨j,Current.axes_mem j,rfl⟩⟩)))

theorem duty (t : Vec) (U : Cells) (b : Bool) (j : Axis) :
    (((prepare t U).rate b).get j:ℚ) = Delta.tariff t b j.1 * (prepare t U).d := by
  cases b <;> simp only [Sheet.rate,prepare,Bool.false_eq_true,ite_false,ite_true,get_eq,fees]
  · exact Current.put_eq (List.mem_append_right _
      (List.mem_map.mpr ⟨j,Current.axes_mem j,rfl⟩))
  · exact Current.put_eq (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j,Current.axes_mem j,rfl⟩)))

theorem value (m : Axis → ℚ) (j : Axis) :
    ((funds m).v.get j:ℚ) = m j * (funds m).n := by
  simp only [funds,get_eq]
  exact Current.put_eq (List.mem_map.mpr ⟨j,Current.axes_mem j,rfl⟩)

end N18.Radial.TinyNative.Delta.Meridian.Mint
