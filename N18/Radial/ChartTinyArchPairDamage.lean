import N18.Radial.ChartTinyArchSplitRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

theorem damaged_upper {d : Table → ℝ} {A : Set Table} {u : Values} {U V : Cells}
    {M K : Bank.Rates} (ha : Obstruction K d A) (hu : Cap.symm K)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (hf : Fits V K)
    (mu : Cap.symm M) (ms : ∀ i j, M i j = M j i) (mf : Fits U M)
    (hle : ∀ i j, K i j ≤ M i j) (hi : Integrable d tableLaw)
    (h : ∀ i, 0 ≤ vector u i) :
    2*(∫ x in A, remainder (contract U u) d x ∂tableLaw) <
      quadratic K (residual (Cap.twin (masses A)) (vector u)) := by
  have he (i : Axis) : vector (contract V u) i ≤ vector (contract U u) i := by
    rw [quote_eq hu hs hf,quote_eq mu ms mf]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle i j) (h j)
  have m (x : Table) : remainder (contract U u) d x ≤ remainder (contract V u) d x :=
    sub_le_sub_left (bill_mono he x) _
  have ig (v : Values) : Integrable (remainder v d) tableLaw := hi.sub (bill_int mark_int _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (setIntegral_mono (ig _).integrableOn (ig _).integrableOn m)
    (by norm_num)) (damaged ha hu hk hs hf hi h)

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
