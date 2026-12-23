import N18.Radial.ChartTinyArchRiseGain
import N18.Radial.ChartTinyArchRiseFactor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Floe Arch.Directed Credit

theorem factor_residual {q : ℚ} (hq : 0 < q) (A : Set Table) (c : Values) (i : Axis) :
    Credit.residual (Cap.twin (masses A)) (vector (amplify q c)) i =
      (q:ℝ)*Credit.residual (Rise.normalized q A) (vector c) i := by
  have hp := (Rat.cast_pos.mpr hq : (0:ℝ) < q)
  rw [Credit.residual,Credit.residual,amplify_eq,Rise.normalized,mul_max_of_nonneg _ _ hp.le,mul_zero,
    mul_sub,mul_div_cancel₀ _ hp.ne']

theorem factor_quadratic {q : ℚ} (hq : 0 < q) (K : Bank.Rates) (A : Set Table) (c : Values) :
    quadratic K (Credit.residual (Cap.twin (masses A)) (vector (amplify q c))) =
      (q:ℝ)^2 * quadratic K (Credit.residual (Rise.normalized q A) (vector c)) := by
  rw [quadratic,quadratic,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [factor_residual hq,factor_residual hq]
  ring

theorem damaged {q : ℚ} (hq : 0 < q) {d : Table → ℝ} {A : Set Table} {c : Values} {U : Cells}
    {K : Bank.Rates} (ha : Obstruction K d A) (hu : Cap.symm K)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (hf : Fits U K)
    (hi : Integrable d tableLaw) (hc : ∀ i, 0 ≤ vector c i) :
    2*(∫ x in A, fees q (remainder (contract U (amplify q c)) d) x ∂tableLaw)/q <
      quadratic K (Credit.residual (Rise.normalized q A) (vector c)) := by
  have h := damaged_upper ha hu hk hs hf hu hs hf (fun _ _ => le_rfl) hi (amplify_nonneg hq hc)
  rw [factor_quadratic hq] at h
  unfold fees
  have hp := (Rat.cast_pos.mpr hq : (0:ℝ) < q)
  rw [integral_div,← mul_div_assoc,div_lt_iff₀ hp,div_lt_iff₀ hp]
  linarith only [h]

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
