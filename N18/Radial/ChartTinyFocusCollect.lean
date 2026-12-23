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
set_option maxHeartbeats 650000

namespace Details

theorem charge_patch (g : Base) (r : TinyNative.Delta.Rates) (p v : Meter.Grid) (i : Axis)
    (B : Patch) (hg : B.Good) :
    decode (v.get i) + improved (B.meanPanel g r) (values p) i ≤
      decode ((Meter.collect p v (fill (B.meanPanel g r))).get i) := by
  rw [collect_eq,decode_add]
  apply add_le_add le_rfl
  refine key_bound _ _ _ (le_max_left ..) ?_
  have hu : 0 ≤ (B.meanPanel g r).u := hg.2.2.1.trans hg.2.2.2.le
  exact width_le _ hu (invoice_patch B p g)

theorem folded (g : Base) (r : TinyNative.Delta.Rates) (p v : Meter.Grid) (i : Axis)
    (ts : List Patch) (hg : ∀ B ∈ ts, B.Good) :
    decode (v.get i) + (ts.map fun B => improved (B.meanPanel g r) (values p) i).sum ≤
      decode ((((ts.map (fun B => B.meanPanel g r)).map fill).foldl (Meter.collect p) v).get i) := by
  induction ts generalizing v with
  | nil => simp
  | cons B bs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.map_cons,List.foldl_cons,← add_assoc]
    exact (add_le_add (charge_patch g r p v i B (hg B (List.mem_cons_self ..))) le_rfl).trans
      (ih _ (fun X h => hg X (List.mem_cons_of_mem _ h)))

theorem tally_ge (g : Base) (r : TinyNative.Delta.Rates) (p : Meter.Grid) (i : Axis)
    {W : Walk} {U : Leg → ℚ} (hw : reached W U = true) :
    billTotal (sheets g r W) (values p) i ≤
      (Meter.tally (Meter.arrange (sheets g r W)) p).get i := by
  let v := TinyNative.Index.mk Quick.empty Quick.empty
  have e : v.get i = 0 := by
    change TinyNative.Delta.entry (if i.2.1 then Quick.empty else Quick.empty) i = 0
    simp only [ite_self,empty_cell]
  have h := folded g r p v i ((pieces W).filter (enabled · g))
    (fun B h => B.good hw (List.mem_filter.mp h).1)
  rw [e,decode_zero,zero_add] at h
  simp only [Meter.tally,Pole.Native.get_eq,Meter.arrange,billTotal,sheets_eq,List.map_map,
    Function.comp_def] at h ⊢
  exact h

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
