import N18.Radial.ChartTinyFocusFlow
import N18.Radial.ChartTinyFocusWeights
import N18.Radial.ChartTinyFocusInvoice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Quick TinyNative.Delta.Shifted
open TinyNative.Delta.Shifted.Meter Arch.Fleet
set_option maxRecDepth 3000
set_option maxHeartbeats 175000

namespace Details

theorem token_eq (D : TinyNative.Key → TinyNative.Node) (s : Stream.Slice)
    (z : Stream.Face) (i : ℕ) :
    token D s z i = if z.speed s i = 0 then none else
      some ⟨max 0 (Quick.up (z.speed s i / 2^s.n)),Meter.rate (z.pane D s i)⟩ := rfl

theorem upper_zero (q : ℚ) : q ≤ rat (max 0 (Quick.up q)) :=
  (le_up q).trans (rat_mono (le_max_right ..))

theorem token_bound (D : TinyNative.Key → TinyNative.Node) (s : Stream.Slice)
    (z : Stream.Face) (i : ℕ) (p : Meter.Grid) :
    z.fee D s i (values p) ≤
      decode (((token D s z i).toList.map (spent p)).sum) := by
  rw [Stream.Face.fee,token_eq]
  split
  · simp [decode_zero]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,spent,decode_mul]
  refine mul_le_mul (upper_zero _) ?_ (le_max_left ..)
    (rat_zero.ge.trans (rat_mono (le_max_left ..)))
  have ht : Monotone rat := fun _ _ h => rat_mono h
  rw [ht.map_max,rat_zero]
  exact max_le_max le_rfl (invoice (z.pane D s i) p (down_rat (z.position s i).angle.a)
    (down_rat (z.position s i).angle.b))

theorem sum_filter_bound {α : Type} (l : List α) (f : α → Option Token)
    (g : α → ℚ) (p : Meter.Grid)
    (h : ∀ x, g x ≤ decode (((f x).toList.map (spent p)).sum)) :
    (l.map g).sum ≤ decode (((l.filterMap f).map (spent p)).sum) := by
  induction l with
  | nil => simp [decode_zero]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    refine (add_le_add (h x) ih).trans ?_
    rw [List.filterMap_cons]
    cases e : f x <;> simp [decode_zero,decode_add]

theorem sum_flat_bound {α : Type} (l : List α) (f : α → List Token)
    (g : α → ℚ) (p : Meter.Grid)
    (h : ∀ x, g x ≤ decode (((f x).map (spent p)).sum)) :
    (l.map g).sum ≤ decode (((l.flatMap f).map (spent p)).sum) := by
  induction l with
  | nil => simp [decode_zero]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,decode_add]
    exact add_le_add (h x) ih

theorem flux_bound (D : TinyNative.Key → TinyNative.Node) (s : Stream.Slice)
    (U : TinyNative.Cells) (i : Axis) :
    Stream.value D s (values (series (U i))) ≤ (Meter.flux D s U).get i := by
  rw [Meter.flux,Pole.Native.get_eq,stream,tokens,Stream.value]
  refine sum_flat_bound _ _ _ _ ?_
  intro z
  exact sum_filter_bound _ _ _ _ (fun j => token_bound D s z j (series (U i)))

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
