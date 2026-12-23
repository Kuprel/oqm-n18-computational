import N18.Radial.ChartMidMeridianBriskHint

namespace N18.Radial.TinyNative.Delta.Meridian.Brisk
open Shifted Quick Fast

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

theorem cell_update (z : Slip) (w : ℤ) :
    cell (if z.width = w then z else {z with width := w}) = ⟨z.b,w⟩ := by
  split
  · next e => rw [← e]; rfl
  rfl

theorem read_start (s : Recall.Delta) : read (start s) = s := by
  have e : cell ∘ tagged = id := by funext x; rfl
  simp only [read,start,List.map_map,e,List.map_id]

theorem read_record (p : Meter.Grid) (s : Delta) (z : Slip) :
    read (record (Coupon.ready p) s z) = Recall.record (Coupon.ready p) (read s) (cell z) := by
  simp only [record,Recall.record,size_eq]
  by_cases h : Coupon.width (Coupon.ready p) z.b = 0
  · simp only [h,read,cell,if_true]
  simp only [read,if_neg h,List.map_cons,cell_update]
  simp only [cell]
  symm
  exact if_neg h

theorem fold_eq (p : Meter.Grid) (s : Delta) (xs : List Slip) :
    read (xs.foldl (record (Coupon.ready p)) s) =
      (xs.map cell).foldl (Recall.record (Coupon.ready p)) (read s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih,read_record]

theorem advance_eq (s : Delta) (p : Meter.Grid) :
    read (advance s p) = Recall.advance (read s) p := by
  have h := fold_eq p ⟨s.sum,[]⟩ s.kept
  unfold advance Recall.advance
  rw [show read s = ⟨s.sum,s.kept.map cell⟩ from rfl]
  dsimp only
  rw [← show read (Delta.mk s.sum []) = Recall.Delta.mk s.sum [] from rfl,← h]
  simp only [read,List.map_reverse]

theorem paid_eq (s : Delta) (p : Axis → ℚ) :
    ((paid s p).1, read (paid s p).2) = Recall.step (read s) p := by
  simp only [paid,Recall.step]
  rw [← advance_eq]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Brisk
