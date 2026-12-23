import N18.Radial.ChartLatitudeFluxByHeight
import N18.Radial.ChartTinySparse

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

theorem separated : Separated := by
  intro b i j hi hj
  exact inactive_both source_high (partner_dead hi) (partner_dead hj) _

theorem metered {ws : List Meter.Slip} (h : signedOff ws = true) :
    ∀ q ∈ ws.map byHeight, FareRow.valid q := by
  intro q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  exact byHeight_valid (checked h w hw) separated

namespace FareRow

def combine (p q : FareRow) : FareRow :=
  ⟨p.l,q.r,fun b i => max (p.fees b i) (q.fees b i)⟩

theorem valid.combine {p q : FareRow} (hp : p.valid) (hq : q.valid) (h : q.l ≤ p.r) :
    (p.combine q).valid := by
  intro T b
  refine Travel.pair (m := (p.r:ℝ)) ((hp T b).widen ?_) ?_
  · intro i
    change (_ : ℝ) ≤ ((max (p.fees b i) (q.fees b i) : ℚ) : ℝ)
    exact_mod_cast le_max_left (p.fees b i) (q.fees b i)
  · refine ((hq T b).narrow (x := (p.r:ℝ)) (Rat.cast_le.mpr h) le_rfl).widen ?_
    intro i
    change (_ : ℝ) ≤ ((max (p.fees b i) (q.fees b i) : ℚ) : ℝ)
    exact_mod_cast le_max_right (p.fees b i) (q.fees b i)

end FareRow

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
