import N18.Radial.ChartLatitudeFluxCost
import N18.Radial.ChartLatitudeFluxBlend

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

/-- It suffices to pay the whole track at the two extreme kernels. -/
theorem all_rates {P : PatchBox} {T : Tilt} {n : ℕ} {A : ℕ → FareRow}
    {r : ℝ} {w : Axis → ℝ}
    (h : P.contains T) (ht : T.t < 1) (hc : fullCover P n A = true)
    (hv : ∀ j < n+1, (A j).valid)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, (1-r)*costAt P n A false i+r*costAt P n A true i ≤ w i) :
    FreeBound T (Bank.both r highPairs) w :=
  FreeBound.blend (billed h ht hc hv false) (billed h ht hc hv true) hr hw

namespace SouthernEdge

def box : PatchBox := ⟨1/10000,3/20000,0,1/20000⟩
def fare (_ : ℕ) := byHeight row

theorem covers : fullCover box 0 fare = true := by decide +kernel

theorem prices {T : Tilt} {r : ℝ} (h : box.contains T) (hr : r ∈ Icc (0:ℝ) 1) :
    FreeBound T (Bank.both r highPairs)
      (fun i => (1-r)*costAt box 0 fare false i+r*costAt box 0 fare true i) := by
  have ht : T.t < 1 := h.1.2.trans_lt (by norm_num [box])
  exact all_rates h ht covers (fun _ _ => byHeight_valid done separated) hr (fun _ => le_rfl)

end SouthernEdge

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
