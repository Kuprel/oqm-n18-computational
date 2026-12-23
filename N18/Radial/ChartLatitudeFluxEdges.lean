import N18.Radial.ChartLatitudeFluxSlips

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

@[noinline] def edge (q : ℚ) :=
  TinyNative.Delta.Directed.raw (TinyNative.stash Pole.Native.table).val
    (lowPairs.map (Pole.Native.entry true)) (highPairs.map (Pole.Native.entry false)) q q

def signedOff (ws : List Meter.Slip) :=
  let l := edge 0
  let r := edge 1
  let d := TinyNative.stash Pole.Native.table
  ws.all fun w => w.check d.val l r

def Paid (w : Meter.Slip) :=
  Limited (Bank.both 0 highPairs) w.span.left w.span.right (fun i => (Meter.lookup w.low i:ℝ)) ∧
  Limited (Bank.both 1 highPairs) w.span.left w.span.right (fun i => (Meter.lookup w.high i:ℝ))

theorem end_bound (q : ℚ) (i j : Axis) :
    Bank.both (q:ℝ) highPairs i j ≤ ((edge q).read i j:ℝ) := by
  rw [edge,Pole.Native.stash_eq]
  exact Arch.Directed.bound_ok highPairs (l:=q) (u:=q) ⟨le_rfl,le_rfl⟩ i j

theorem checked {ws : List Meter.Slip} (h : signedOff ws = true) :
    ∀ w ∈ ws, Paid w := by
  intro w hw
  have q := both (end_bound 0) (end_bound 1) (List.all_eq_true.mp h w hw)
  simpa only [Paid,Rat.cast_zero,Rat.cast_one] using q

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
