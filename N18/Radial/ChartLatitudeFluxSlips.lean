import N18.Radial.ChartLatitudeFluxAccount
import N18.Radial.ChartLatitudeFluxTwins
import N18.Radial.ChartTinyDeltaCurrentScale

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

theorem charges_eq (q : Meter.Span) (U : Meter.Kernel) (i : Axis) :
    (Meter.chargesFor (Meter.tokens Pole.Native.table q.slice) U q.floor).get i =
      (toll Pole.Native.table q U).get i := by
  rw [Meter.chargesFor,Pole.Native.get_eq,toll_eq]
  split
  · rfl
  rw [cost,Meter.flux,Pole.Native.get_eq]
  rfl

theorem under {q : Meter.Span} {U : Meter.Kernel} {a : Array ℕ} {K : Bank.Rates}
    (hk : ∀ i j, K i j ≤ (U.read i j:ℝ)) (h : Valid q)
    (ha : Meter.below (Meter.chargesFor (Meter.tokens Pole.Native.table q.slice) U q.floor)
      a = true) :
    Limited K q.left q.right (fun i => (Meter.lookup a i:ℝ)) := by
  refine (Limited.measured hk h).widen ?_
  intro i _
  have e := of_decide_eq_true (List.all_eq_true.mp ha i (Current.axes_mem i))
  rw [charges_eq] at e
  exact Rat.cast_le.mpr e

theorem both {w : Meter.Slip} {U V : Meter.Kernel} {K L : Bank.Rates}
    (hk : ∀ i j, K i j ≤ (U.read i j:ℝ)) (hl : ∀ i j, L i j ≤ (V.read i j:ℝ))
    (h : w.check (TinyNative.stash Pole.Native.table).val U V = true) :
    Limited K w.span.left w.span.right (fun i => (Meter.lookup w.low i:ℝ)) ∧
    Limited L w.span.left w.span.right (fun i => (Meter.lookup w.high i:ℝ)) := by
  simp only [Meter.Slip.check,Pole.Native.stash_eq,Bool.and_eq_true,Meter.Span.passed,
    decide_eq_true_eq,Meter.twins] at h
  exact ⟨under hk h.1 h.2.1,under hl h.1 h.2.2⟩

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
