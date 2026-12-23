import N18.Radial.ChartTinyFocusBuckets
import N18.Radial.ChartTinyArchAccrue
import N18.Radial.ChartTinyFocusSigned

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
set_option maxHeartbeats 650000

namespace Details

def contribution (w : ℤ) (i : Axis) (e : Meter.Entry) :=
  if i.1 = e.k then
    weigh w ((if i.2.1 then e.pos else e.neg).get i.2.2)
  else 0

theorem add_eq (w : ℤ) (v : Meter.Grid) (i : Axis) (e : Meter.Entry) :
    (Meter.add w v e).get i = v.get i + contribution w i e := by
  have h (v : Meter.Grid) (i : Axis) :
      v.get i = TinyNative.Delta.entry (if i.2.1 then v.pos else v.neg) i := rfl
  rw [h,h]
  cases b : i.2.1 <;>
    simp [Meter.add,paid_cell,contribution,b,Pole.Native.get_ofFn,ite_mul]

theorem fold_add (w : ℤ) (i : Axis) (v : Meter.Grid) (es : List Meter.Entry) :
    (es.foldl (Meter.add w) v).get i =
      v.get i + (es.map (contribution w i)).sum := by
  induction es generalizing v with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,add_eq,List.map_cons,List.sum_cons,add_assoc]

theorem weight_nn (w : ℤ) (hw : 0 ≤ w) (A : MeanPanel) (i : Axis) :
    0 ≤ weigh w (Meter.charge A i) :=
  le_min (mul_nonneg hw (le_max_left ..)) (mul_nonneg radix_pos.le (le_max_left ..))

theorem contribution_datum (w : ℤ) (A : MeanPanel) (i : Axis) (k : Fin 22) :
    contribution w i (datum A k) = if i.1 = k then weigh w (Meter.charge A i) else 0 := by
  rcases i with ⟨j,b,l⟩
  by_cases e : j = k
  · subst k
    cases b <;> simp [contribution,datum,row,Pole.Native.get_ofFn]
  simp [contribution,datum,e]

theorem collect_eq (v p : Meter.Grid) (i : Axis) (A : MeanPanel) :
    (Meter.collect p v (fill A)).get i =
      v.get i + (A.pane.e.caps.map fun k =>
        if i.1 = k.1 then weigh (bucketWidth p (fill A)) (Meter.charge A i) else 0).sum := by
  unfold Meter.collect
  dsimp only
  split
  next h =>
    have hz : weigh (bucketWidth p (fill A)) (Meter.charge A i) = 0 := by
      rw [weigh,h,zero_mul]
      exact min_eq_left (mul_nonneg radix_pos.le (le_max_left ..))
    simp [hz]
  rw [fold_add]
  simp only [fill,List.map_map,Function.comp_def,contribution_datum]

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
