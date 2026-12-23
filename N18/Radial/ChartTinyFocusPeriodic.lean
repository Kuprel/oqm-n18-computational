import N18.Radial.ChartTinyFocusAngular
import N18.Radial.ChartTinyFocusMoments
import N18.Radial.ChartTinyFocusTotal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

open Arch

theorem radial_le {P : Vane.Pane} {s b : Bool} {R : Frame}
    (hp : Bound P s b R) (hR : Interior R) (i : Axis) :
    mark i (tag s b R) ≤ (Shifted.radial P i:ℝ) * Cap.shape i.2.2 (Phase.x R^2) := by
  rw [Bound.mark_eq hR,Shifted.radial,Rat.cast_max,Rat.cast_mul]
  refine mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) (Arch.Directed.shape_nn ..)
  exact mul_le_mul (hp.hat _) (hp.side_ok _) (Bound.side_nn ..)
    ((Arch.hat_nn s b R i.1).trans (hp.hat _))

theorem periodic_cells {A : Set Table} (s b : Bool) (S : Strip)
    {l u : ℝ} {L : ℚ} {w : Fast.Word} {a : Arc}
    (hl : l ≤ u) (hu : u-l = L) (hw : w.interval.Holds S.k⁻¹)
    (hc : Calibrated a S.α S.β) (r : Factor) (hr : Arch.bounds r) (j : Fin 3)
    {F : Table → ℝ} {H : ℝ} (hn : 0 ≤ H)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l u, x = tag s b R ∧ F x ≤ H * periodic r j (S.angle R)) :
    Major A F (H*((TinyNative.Delta.amounts r a w L).get j:ℝ)) := by
  let I := ∫ y in Icc S.α S.β, periodic r j y ∂unitLaw
  refine Major.widen (Arch.weighted s b S (P := 1) (Q := 0) hl hn le_rfl
    (periodic_cont r j) (periodic_nn hr j) (M := I/S.k) le_rfl ?_) ?_
  · intro x hx
    obtain ⟨R,hR,e,g⟩ := h x hx
    exact ⟨R,hR,e,by simpa only [zero_mul,sub_zero,max_eq_right zero_le_one,mul_one] using g⟩
  have h' := sub_nonneg.mpr hl
  have ht := hc.amount hw r j L
  rw [← hu] at ht
  norm_num [gain,max_eq_left h']
  linarith only [mul_le_mul_of_nonneg_left ht hn]

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
