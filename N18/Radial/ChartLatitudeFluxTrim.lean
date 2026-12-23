import N18.Radial.ChartLatitudeFluxQuote
import N18.Radial.ChartLatitudeFluxParcel
import N18.Radial.ChartTinyFocusVelocity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta
set_option maxRecDepth 4096

open Arch.Directed TinyNative.Delta.Shifted

theorem FreeBound.trim {T : Tilt} {K : Bank.Rates} {a b : Axis → ℝ}
    (ha : FreeBound T K a) (hh : ∀ i j, partner i → partner j → K i j = 0)
    (hv : ∀ i, ¬partner i → a i ≤ b i)
    (hz : ∀ i, partner i → b i = 0) :
    FreeBound T K b := by
  intro i
  by_cases hi : partner i
  · rw [hz i hi,mul_zero]
    refine Major.none ?_
    intro x hx
    rw [billAt_eq]
    refine Finset.sum_nonpos ?_
    intro j _
    by_cases hj : partner j
    · rw [hh i j hi hj,zero_mul]
    rw [mark_none hj (removed_other hx.1),mul_zero]
  exact (ha i).widen (mul_le_mul_of_nonneg_left (hv i hi) T.bias.1)

theorem primary_flux (D : TinyNative.Key → TinyNative.Node) (s : Stream.Slice)
    (U : TinyNative.Cells) (i : Axis) :
    (Meter.primaryFlux D s U).get i =
      if 9 ≤ i.1.val then 0 else (Meter.flux D s U).get i := by
  simp only [Meter.primaryFlux,Meter.flux,Pole.Native.get_eq]

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
