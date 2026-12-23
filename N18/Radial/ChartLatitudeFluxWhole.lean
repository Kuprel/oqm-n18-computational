import N18.Radial.ChartLatitudeFluxEdges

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

theorem cross_other {D E : Rotation} {x : Table} (h : x ∈ crosses D E) : ¬primary x := by
  obtain ⟨C,b,e,_,hs,hx,_⟩ := h
  rw [hx]
  exact hs

theorem Limited.full {K : Bank.Rates} {l r : ℝ} {v : Axis → ℝ}
    (h : Limited K l r v)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    (hn : ∀ i, 0 ≤ v i) : Fare K l r v := by
  obtain ⟨u,g,hu⟩ := h
  intro D E a b c d e f z i
  by_cases hi : partner i
  · refine Major.widen (Major.none ?_) (mul_nonneg (sub_nonneg.mpr c) (hn i))
    intro x hx
    rw [billAt_eq]
    refine Finset.sum_nonpos ?_
    intro j _
    by_cases hj : partner j
    · rw [hh i j hi hj,zero_mul]
    rw [mark_none hj (cross_other hx.1),mul_zero]
  exact (g D E a b c d e f z i).widen (mul_le_mul_of_nonneg_left (hu i hi)
    (sub_nonneg.mpr c))

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
