import N18.Radial.ChartLatitudeMeridianAdjusted
import N18.Radial.ChartLatitudeMeridianBalance
import N18.Radial.ChartTinyFocusInvoice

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

namespace Grid
open Pole Arch.Fleet

def discount (D : TinyNative.Key → TinyNative.Node) (q : ℚ) (k : Fin 22) : ℚ :=
  (Balance.deduction D q k : ℚ)/Meter.unit

theorem discount_le (D : TinyNative.Key → TinyNative.Node) (q : ℚ) (k : Fin 22) :
    discount D q k ≤ q * (D k).m := by
  rw [discount,Balance.deduction,div_le_iff₀ Details.unit_pos]
  exact Int.floor_le _

def ledger (D : TinyNative.Key → TinyNative.Node) (P : Vane.Pane)
    (v : Axis → ℚ) (q : ℚ) :=
  Envelope.bound (P.e.caps.map fun k =>
    (k.2,P.e.weights.price (Shifted.faces v P.y k.1) - discount D q k.1))

theorem receipt (D : TinyNative.Key → TinyNative.Node) (P : Vane.Pane)
    (p : Meter.Grid) (q : ℚ)
    (hx : rat (Quick.down P.e.weights.low) = P.e.weights.low)
    (hy : rat (Quick.down P.e.weights.high) = P.e.weights.high) :
    ledger D P (Details.values p) q ≤
      rat (Balance.due (Meter.rate P) p (Balance.charge D (Meter.rate P) q)) := by
  unfold ledger Balance.due Balance.gross Balance.charge Meter.rate
  simp only [List.map_map,Function.comp_def]
  refine Details.due_le (fun z _ => le_up z.2) ?_
  intro z _
  simp only [Meridian.Balance.line]
  rw [Int.cast_sub,Details.price_eq,hx,hy,sub_mul,discount,div_mul_cancel₀ _ Details.unit_pos.ne']

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
