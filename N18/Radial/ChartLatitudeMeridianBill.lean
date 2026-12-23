import N18.Radial.ChartLatitudeMeridian
import N18.Radial.ChartTinyArchPierHeight
import N18.Radial.ChartTinyFocusBill

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

theorem Bound.after_price {P : Vane.Pane} {R : Frame}
    (h : Bound P true true R) (he : Interior R) (v : Axis → ℚ) (s : ℚ) :
    bill mark (fun i => (v i:ℝ)) (northTag R) - (s:ℝ)*Hats.height R ≤
      (after Pole.Native.table P v s:ℝ) := by
  let f := fun i => P.e.weights.price (Shifted.faces v P.y i) - s*(Pole.Native.table i).m
  obtain ⟨u,eq,hu⟩ := h.e.2
  have ht := Arch.value f u (Arch.hat_nn true true R) hu (Arch.hat_one true true he)
  change bill mark _ (tag true true R) - _ ≤ _
  rw [bill,Fintype.sum_prod_type]
  conv_lhs =>
    rhs
    rw [← Arch.Berth.height_sum R,mul_sum]
  rw [← sum_sub_distrib]
  simp only [after,eq,TinyNative.Delta.collect,List.map_map,Function.comp_def,Arch.segment,f] at ht ⊢
  refine le_trans (sum_le_sum fun i _ => ?_) ht
  rw [Rat.cast_sub,Rat.cast_mul,mul_sub,mul_left_comm _ (s:ℝ)]
  exact sub_le_sub (h.price he v i) le_rfl

theorem Bound.corner_price {P : Vane.Pane} {R : Frame}
    (h : Bound P true true R) (he : Interior R) (v w : Axis → ℚ) (s c : ℚ) :
    bill mark (fun i => (v i:ℝ)) (northTag R) + (c:ℝ)*
      (bill mark (fun i => (w i:ℝ)) (northTag R) - (s:ℝ)*Hats.height R) ≤
        (corner Pole.Native.table P v w s c:ℝ) := by
  apply le_trans _ (h.after_price he (addFee v w c) (s*c))
  simp only [addFee,bill,Rat.cast_add,Rat.cast_mul,mul_add,Finset.sum_add_distrib,
    mul_left_comm _ (c:ℝ),← mul_sum]
  exact le_of_eq (by ring)


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
