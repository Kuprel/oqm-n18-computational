import N18.Radial.ChartTinyNativeBoard
import N18.Radial.ChartTinyNativeRead
import N18.Radial.ChartTinyClosure

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

open Pole.Native
namespace FastCheck

def board (ps : List Patch) (l u : ℚ) : Cells :=
  (TinyNative.Cap.board Pole.Native.table (lowPairs.map (Pole.Native.entry true)) (ps.map (Pole.Native.entry false)) l u).read

def actual (U : Cells) : Rates := fun i j => (U i j:ℝ)

theorem all_axis {f : Axis → Bool} (h : TinyNative.Cap.all f = true) (i : Axis) : f i = true := by
  have k : i.2.1 ∈ [true,false] := by cases i.2.1 <;> simp
  have e := List.all_eq_true.mp h i.1 (List.mem_finRange _)
  exact List.all_eq_true.mp (List.all_eq_true.mp e i.2.1 k) i.2.2 (List.mem_finRange _)

theorem allowed_ok {U : Cells} (h : TinyNative.Cap.allowed Pole.Native.table U = true) :
    (∀ i j, actual U i j = actual U j i) ∧ symm (actual U) ∧ bound (actual U) := by
  have v (i j : Axis) := of_decide_eq_true (all_axis (all_axis h i) j)
  refine ⟨fun i j => congrArg Rat.cast (v i j).1,fun i j => congrArg Rat.cast (v i j).2.1,?_⟩
  intro i j hj
  have u := (v i j).2.2 hj
  unfold actual elevation
  unfold Pole.Native.table Pole.Native.node at u
  split <;> rename_i e
  · rw [if_pos e] at u
    exact_mod_cast u
  · rw [if_neg e] at u
    exact_mod_cast u

theorem edge_bound (ps : List Patch) (l u : ℚ) (i j : Axis) :
    max ((1-(l:ℝ))*Bank.both 0 ps i j + l*Bank.both 1 ps i j)
      ((1-(u:ℝ))*Bank.both 0 ps i j + u*Bank.both 1 ps i j) ≤
        actual (board ps l u) i j := by
  have hp : TinyNative.Cap.peak (kernel true lowPairs) (kernel false ps) l u i j ≤ board ps l u i j := by
    rw [board,TinyNative.Cap.board,Pole.Native.stash_eq,← Pole.Native.patches,
      ← Pole.Native.patches]
    simp only [Pole.Native.matrix_cached,Pole.Native.matrix_eq]
    simp only [TinyNative.Cap.clip,
      TinyNative.Index.read,Pole.Native.get_eq]
    exact le_max_left _ _
  refine le_trans (le_of_eq ?_) (Rat.cast_le.mpr hp)
  simp only [TinyNative.Cap.peak,TinyNative.Cap.chord,Rat.cast_max,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_one,base_ok ps i j,top_ok ps i j]

theorem bound_ok (ps : List Patch) {l u : ℚ} {r : ℝ} (hr : r ∈ Icc (l:ℝ) u)
    (i j : Axis) : Bank.both r ps i j ≤ actual (board ps l u) i j := by
  refine le_trans ?_ (edge_bound ps l u i j)
  have e : Bank.both r ps i j =
      (1-r)*Bank.both 0 ps i j+r*Bank.both 1 ps i j := by
    unfold Bank.both Bank.rule blend
    ring
  rw [e]
  rcases le_total (Bank.both 0 ps i j) (Bank.both 1 ps i j) with h|h
  · refine le_max_of_le_right ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]
  refine le_max_of_le_left ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr h)]

end FastCheck

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
