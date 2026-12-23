import N18.Radial.ChartMidMeridianLockerFold

namespace N18.Radial.TinyNative.Delta.Meridian.Locker
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.LatitudeBand.Grid (payKey_get)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem cells_start (xs : List Balance.Cell) : cells (start xs) = xs := by
  simp [cells,start,Function.comp_def]

theorem valid_start (xs : List Balance.Cell) : Valid (start xs) := by
  constructor
  · simp [start,Correct]
  intro i
  induction xs with
  | nil => exact empty_get i
  | cons z zs ih =>
    simp only [start,List.map_cons,bills_cons,charge,Bool.false_eq_true,↓reduceIte,zero_add] at ih ⊢
    exact ih

theorem valid_step (a : Balance.Pair) {s : Ledger} (h : Valid s) : Valid (step a s).2 := by
  obtain ⟨hc,he⟩ := (finish_fold a s h).1
  constructor
  · intro z hz
    exact hc _ (List.mem_reverse.mp hz)
  intro i
  change (advance a s).saved.fixed.get i = bills i (advance a s).saved.kept.reverse
  rw [he]; simp [bills]

theorem post_fold (xs : List (Balance.Cell × ℚ)) (v : Meter.Grid) (i : Axis) :
    (xs.foldl Front.post v).get i = v.get i + (xs.map (amount i)).sum := by
  induction xs generalizing v with
  | nil => simp
  | cons t xs ih =>
    rw [List.foldl_cons,ih,post_get,List.map_cons,List.sum_cons,add_assoc]

theorem step_eq (a : Balance.Pair) {s : Ledger} (h : Valid s) :
    ((step a s).1,cells (step a s).2) = Front.step a (cells s) := by
  obtain ⟨_,hc,he⟩ := finish_fold a s h
  change (tabulate (fun i => rat (total i (advance a s))),
    (advance a s).saved.kept.reverse.map Note.cell) =
    (tabulate (fun i => rat (((settled a s.kept).foldl Front.post empty).get i)),
      (settled a s.kept).map Prod.fst)
  rw [List.map_reverse]
  unfold cells at hc
  rw [hc]
  simp only [post_fold,empty_get,zero_add,he]

end N18.Radial.TinyNative.Delta.Meridian.Locker
