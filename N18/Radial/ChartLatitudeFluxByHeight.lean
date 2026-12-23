import N18.Radial.ChartLatitudeFluxPrepaid
import N18.Radial.ChartLatitudeFluxSouthern

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

def corner (b : Bool) : Bank.Rates := Bank.both (if b then 1 else 0) highPairs

def Separated : Prop :=
  ∀ b i j, partner i → partner j → corner b i j = 0

/-- A fee for a whole interval of heights, expressed per unit of bias. -/
structure FareRow where
  l : ℚ
  r : ℚ
  fees : Bool → Axis → ℚ

def FareRow.valid (q : FareRow) : Prop :=
  ∀ (T : Tilt) (b : Bool), Travel (corner b) T q.l q.r (fun i => (q.fees b i : ℝ))

def byHeight (s : Meter.Slip) : FareRow :=
  let x := s.span.left
  let y := s.span.right
  let m := 1-min (x*x) (min (x*y) (y*y))
  ⟨x, y, fun b i => m * Meter.lookup (if b then s.high else s.low) i⟩

theorem byHeight_valid {s : Meter.Slip} (hs : Paid s) (he : Separated) :
    (byHeight s).valid := by
  intro T b
  have hw : Limited (corner b) s.span.left s.span.right
      (fun i => (Meter.lookup (if b then s.high else s.low) i : ℝ)) := by
    cases b
    · exact hs.1
    · exact hs.2
  refine Travel.of_limited hw (he b) ?_ ?_
  · intro i
    unfold Meter.lookup
    push_cast
    positivity
  · intro i
    simp only [byHeight, metric, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_min]
    exact le_rfl

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
