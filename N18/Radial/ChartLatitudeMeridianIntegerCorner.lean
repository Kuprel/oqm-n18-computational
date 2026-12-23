import N18.Radial.ChartLatitudeMeridianReceipt
import N18.Radial.ChartLatitudeMeridianStore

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

theorem adjusted_price {P : Vane.Pane} {R : Frame}
    (h : Bound P true true R) (he : Interior R) (v : Axis → ℚ) (s : ℚ) :
    bill mark (fun i => (v i:ℝ)) (northTag R) - (s:ℝ)*Hats.height R ≤
      (ledger Native.table P v s:ℝ) := by
  let f := fun i => P.e.weights.price (Shifted.faces v P.y i) - discount Native.table s i
  obtain ⟨u,eq,hu⟩ := h.e.2
  have ht := Arch.value f u (Arch.hat_nn true true R) hu (Arch.hat_one true true he)
  change bill mark _ (tag true true R) - _ ≤ _
  rw [bill,Fintype.sum_prod_type]
  conv_lhs =>
    rhs
    rw [← Arch.Berth.height_sum R,mul_sum]
  rw [← sum_sub_distrib]
  simp only [ledger,eq,TinyNative.Delta.collect,List.map_map,Function.comp_def,Arch.segment,f] at ht ⊢
  refine le_trans (sum_le_sum fun i _ => ?_) ht
  rw [Rat.cast_sub,mul_sub,mul_left_comm (s:ℝ)]
  refine sub_le_sub (h.price he v i) (mul_le_mul_of_nonneg_left ?_ (Arch.hat_nn true true R i))
  rw [← Rat.cast_mul]
  exact Rat.cast_le.mpr (discount_le ..)

theorem integer_corner {P : Vane.Pane} {R : Frame}
    (h : Bound P true true R) (he : Interior R)
    (hx : rat (Quick.down P.e.weights.low) = P.e.weights.low)
    (hy : rat (Quick.down P.e.weights.high) = P.e.weights.high)
    (v w : Axis → ℚ) (s c : ℚ) :
    bill mark (fun i => (v i:ℝ)) (northTag R) + (c:ℝ)*
      (bill mark (fun i => (w i:ℝ)) (northTag R) - (s:ℝ)*Hats.height R) ≤
        (rat (Balance.due (Meter.rate P) (Meter.series (addFee v w c))
          (Balance.charge Native.table (Meter.rate P) (s*c))):ℝ) := by
  let p := Meter.series (addFee v w c)
  have mon : ∀ i, ((addFee v w c i:ℚ):ℝ) ≤ (Details.values p i:ℝ) := by
    intro i
    rw [Details.values,show p = TinyNative.tabulate (fun j => Quick.up (addFee v w c j)) from rfl,
      Native.get_eq]
    exact Rat.cast_le.mpr (le_up _)
  apply le_trans _ (Rat.cast_le.mpr (receipt _ _ _ _ hx hy))
  apply le_trans _ (adjusted_price h he (Details.values p) (s*c))
  apply le_trans _ (sub_le_sub (Tiny.bill_mono mon _) le_rfl)
  simp only [addFee,bill,Rat.cast_add,Rat.cast_mul,mul_add,Finset.sum_add_distrib,
    mul_left_comm _ (c:ℝ),← mul_sum]
  exact le_of_eq (by ring)

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
