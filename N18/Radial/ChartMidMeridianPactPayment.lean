import N18.Radial.ChartMidMeridianPactCost

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Pact
open Quick

variable {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
  {u v : Axis → ℝ} {p : Axis → ℚ}

theorem fees_ge (p : Axis → ℚ) (i : Axis) : p i ≤ Details.values (Meter.series p) i := by
  rw [Details.values,Meter.series,Pole.Native.get_eq]
  exact Arch.Fleet.le_up _

def expense (f q : Meter.Grid) (t : Piece) :=
  premium (Bill.ready f) t * Coupon.width (Coupon.ready q) t.1

theorem spent (g : Base) (r : TinyNative.Delta.Rates) (f q : Meter.Grid)
    (B : Patch) (hg : B.Good) :
    max 0 ((B.estimate g r).quote (Details.values f)) *
      ((B.estimate g r).angle * (B.estimate g r).length (Details.values q)) ≤
      Meter.decode (expense f q (piece g r B)) := by
  rw [← mul_assoc,expense,Details.decode_mul,Coupon.width_eq]
  have a := price g r f B
  have hn : 0 ≤ (B.estimate g r).angle := by
    change 0 ≤ 1/(2:ℚ)^B.F.n
    positivity
  have hb := mul_nonneg (le_max_left 0 ((B.estimate g r).quote (Details.values f))) hn
  have hu : 0 ≤ (B.meanPanel g r).u := hg.2.2.1.trans hg.2.2.2.le
  have hl : 0 ≤ (B.estimate g r).length (Details.values q) := le_max_left ..
  exact mul_le_mul a (Details.width_le _ hu (Details.invoice_patch B q g)) hl (hb.trans a)

theorem charged (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0) (hp : ∀ i, u i ≤ (p i:ℝ))
    (f : Axis → ℚ) (B : Patch) (hg : B.Good) :
    Major (domain Q v u B) (bill mark (fun i => (f i:ℝ)))
      (Meter.decode (expense (Meter.series f) (Meter.series p) (piece g r B)):ℝ) := by
  apply Major.widen _ (Rat.cast_le.mpr (spent g r _ _ B hg))
  rw [Rat.cast_mul,Rat.cast_mul,B.angle_span]
  have hh : ∀ i, u i ≤ (Details.values (Meter.series p) i:ℝ) :=
    fun i => (hp i).trans (Rat.cast_le.mpr (fees_ge p i))
  refine Patch.mass_bound h k hg hv (fun _ hx => hx.1) ?_ (Rat.cast_nonneg.mpr (le_max_left ..)) ?_
  · intro x hx
    exact (hx.2.trans (bill_mono hh x)).trans
      (Patch.quote_le h hg hx.1 r (Details.values (Meter.series p)))
  intro x hx
  exact ((bill_mono (fun i => (Rat.cast_le.mpr (fees_ge f i))) x).trans
    (Patch.quote_le h hg hx.1 r (Details.values (Meter.series f)))).trans
    (Rat.cast_le.mpr (le_max_right ..))

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
end
end N18.Interpolation.LabelLaw.Ball
