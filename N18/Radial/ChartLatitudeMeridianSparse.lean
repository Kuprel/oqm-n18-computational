import N18.Radial.ChartLatitudeMeridianGrid
import N18.Radial.ChartLatitudeMeridianPaid
import N18.Radial.ChartLatitudeFluxContribution

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

open Pole Arch.Fleet TinyNative.Delta.Quick
namespace Grid

theorem payKey_get (P : Vane.Pane) (q : TinyNative.Delta.Row ℚ) (v : Meter.Grid) (i : Axis) (e : Fin 22 × ℚ) :
    (payKey P q v e).get i = v.get i + if i.1 = e.1 then Meridian.portion P q i else 0 := by
  have h (v : Meter.Grid) (i : Axis) :
      v.get i = TinyNative.Delta.entry (if i.2.1 then v.pos else v.neg) i := rfl
  rw [h,h]
  by_cases a : i.1 = e.1
  · rcases i with ⟨j,b,l⟩
    change j = e.1 at a
    subst j
    cases b <;> simp [payKey,paid_cell,Native.get_ofFn]
  cases b : i.2.1 <;> simp [payKey,paid_cell,Native.get_ofFn,a]

theorem contribution (P : Vane.Pane) (q : TinyNative.Delta.Row ℚ) (v : Meter.Grid) (i : Axis) :
    rat (v.get i) + Shifted.mean P q i ≤ rat ((Meridian.collect v P q).get i) := by
  let n := Meridian.portion P q i
  have hn : 0 ≤ n := le_max_left _ _
  have g (xs : List (Fin 22 × ℚ)) (a : Meter.Grid) :
      (xs.foldl (payKey P q) a).get i =
        a.get i + (xs.map fun k => if i.1 = k.1 then n else 0).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,payKey_get,List.map_cons,List.sum_cons,add_assoc]
  have h (xs : List (Fin 22 × ℚ)) :
      (if Envelope.height xs i.1 = 0 then 0 else n) ≤
        (xs.map fun k => if i.1 = k.1 then n else 0).sum := by
    induction xs with
    | nil => simp [Envelope.height]
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,Envelope.height]
      by_cases h : i.1 = x.1
      · rw [if_pos h,if_pos h.symm]
        have hn' : 0 ≤ (if Envelope.height xs i.1 = 0 then 0 else n) := by split <;> simp [hn]
        exact le_trans (b := n) (by split <;> simp [hn])
          (le_add_of_nonneg_right (hn'.trans ih))
      rw [if_neg h,if_neg (Ne.symm h),zero_add]
      exact ih
  rw [Meridian.collect,g,rat,rat,Int.cast_add,add_div]
  refine add_le_add le_rfl (le_trans ?_ (rat_mono (h P.e.caps)))
  split
  next e => simp [Shifted.mean,Shifted.radial,e,rat]
  exact (le_up _).trans (rat_mono (le_max_right ..))


end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
