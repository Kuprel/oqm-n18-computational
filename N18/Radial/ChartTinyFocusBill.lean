import N18.Radial.ChartTinyFocusSigns

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

namespace Bound
variable {s b : Bool} {P : Vane.Pane} {R : Frame}

theorem pitch_sum (R : Frame) (v : Row ℚ) :
    Arch.pitch (Phase.x R^2) v =
      ∑ j : Fin 3, (2 * Cap.shape j (Phase.x R^2)) * (v.get j:ℝ) := by
  simp [Fin.sum_univ_succ,Arch.pitch,Cap.shape]
  ring

theorem price (h : Bound P s b R) (hR : Interior R) (v : Axis → ℚ) (k : Fin 22) :
    (∑ j : Slot, mark (k,j) (tag s b R) * (v (k,j):ℝ)) ≤
      Bank.hat k s b (Hats.height R) * (P.e.weights.price (Shifted.faces v P.y k):ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Arch.pitch_upper _ _ h.e.1) (Arch.hat_nn s b R k))
  rw [pitch_sum,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [mark_eq hR,Shifted.faces,Pole.Native.get_ofFn]
  have hu := Arch.vane_roof h.x (v (k,true,j)) (v (k,false,j))
  have hm := mul_le_mul_of_nonneg_left hu (mul_nonneg (Arch.hat_nn s b R k)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Arch.Directed.shape_nn R j)))
  norm_num [sign]
  linarith only [hm]

theorem bill_le (h : Bound P s b R) (hR : Interior R) (v : Axis → ℚ) :
    bill mark (fun i => (v i:ℝ)) (tag s b R) ≤ (Shifted.bill v P:ℝ) := by
  let f := fun k => P.e.weights.price (Shifted.faces v P.y k)
  rw [bill,Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun k _ => h.price hR v k) ?_
  obtain ⟨u,e,hu⟩ := h.e.2
  have ht := Arch.value f u (Arch.hat_nn s b R) hu (Arch.hat_one s b hR)
  simp only [Shifted.bill,e,TinyNative.Delta.collect,List.map_map,Function.comp_def,Arch.segment,f] at ht ⊢
  exact ht

end Bound

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
