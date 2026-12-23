import N18.Radial.ChartLatitudeFluxTrim
import N18.Radial.ChartTinyArchVaneMatrix

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

namespace Ledger

def Valid (q : Meter.Span) := 0 < q.floor ∧ 0 < q.dust ∧ q.dust ≤ 1/10 ∧
  q.floor^2 ≤ 1-q.left^2 ∧ q.floor^2 ≤ 1-q.right^2

def toll (D : TinyNative.Key → TinyNative.Node) (q : Meter.Span)
    (U : TinyNative.Index (TinyNative.Index ℚ)) :=
  Meter.quoted D U (intervalSlice q.left q.right q.dust q.n) q.floor

def cost (q : Meter.Span) (U : TinyNative.Cells) (i : Axis) :=
  (Meter.flux Pole.Native.table (intervalSlice q.left q.right q.dust q.n) U).get i /
    q.floor

theorem toll_eq (q : Meter.Span) (U : TinyNative.Index (TinyNative.Index ℚ)) (i : Axis) :
    (toll Pole.Native.table q U).get i =
    if 9 ≤ i.1.val then 0 else cost q U.read i := by
  rw [toll,Meter.quoted,Pole.Native.get_eq,primary_flux,cost]
  split <;> simp

theorem fare {q : Meter.Span} {U : TinyNative.Cells} {K : Bank.Rates}
    (hk : ∀ i j, K i j ≤ (U i j:ℝ)) (h : Valid q) :
    Fare K q.left q.right (fun i => (cost q U i:ℝ)) := by
  obtain ⟨hm,hd,hs,hl,hr⟩ := h
  refine Fare.of_meter (n := q.n) hk hm hd hs hl hr ?_
  intro i
  rw [cost,Rat.cast_div]

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
