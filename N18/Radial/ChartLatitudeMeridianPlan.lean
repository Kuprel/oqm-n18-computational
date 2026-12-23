import N18.Radial.ChartLatitudeMeridianCharge
import N18.Radial.ChartLatitudeFluxExtremes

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

structure Plan where
  u : ℚ
  ss : List Fence
  leg : Walk
  maxLeg : Leg → ℚ

def Plan.valid (d : Plan) := reaches d.u 0 d.ss && reached d.leg d.maxLeg

def margin (g : Base) (r : TinyNative.Delta.Rates) (d : Plan) (p : Axis → ℚ) :=
  (Meter.tally (Meter.arrange (sheets g r d.leg)) (Meter.series p)).get

def step (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (p w : Axis → ℚ) (s : ℚ) :=
  select (priceList g r d.ss p w s) (margin g r d p)

/-- Update both halves of the mass bound using a single price vector. -/
theorem step_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {p w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hp : ∀ i, Tiny.quote K (masses A) i ≤ (p i:ℝ)) (s : ℚ) :
    ∀ i, masses A i ≤ (step g r d p w s i:ℝ) := by
  rw [Plan.valid,Bool.and_eq_true] at hv
  have hz : ∀ i, Tiny.partner i → (w i:ℝ) = 0 := by
    intro i hi
    rw [hw i hi,Rat.cast_zero]
  exact advance ha ho hu hp (split (total h k hv.1 p w s) (measured h k hv.2 he hz p))

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
