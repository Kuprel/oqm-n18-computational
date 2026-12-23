import N18.Radial.ChartTinyArchClash
import N18.Radial.ChartTinyDeltaSplit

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

theorem total_split (Q : Scenario) (p v : Values) :
    remainder (Split.late v) (due Q (Split.early p v)) = remainder v (due Q p) := by
  have add (i : Axis) :
      vector (Split.early p v) i + vector (Split.late v) i = vector p i + vector v i := by
    simp only [Split.early,Split.late,vector_create,entry_face,Rat.cast_add]
    split <;> simp [vector]
  funext x
  simp only [remainder,due,sub_sub,bill,← Finset.sum_add_distrib,← mul_add,add]

theorem weakened {Q : Scenario} {A : Set Table} {K : Bank.Rates} {U : Cells}
    {p u : Values} (ha : Obstruction K (due Q p) A)
    (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (hc : ∀ i, 0 ≤ vector u i) :
    Obstruction K (due Q (Split.early p (contract U u))) A := by
  let r := Split.early p (contract U u)
  have grow (i : Axis) : vector p i ≤ vector r i := by
    have z : 0 ≤ vector (contract U u) i := by
      rw [quote_eq hu hs h]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hk i j) (hc j)
    simp only [r,Split.early,vector_create,entry_face,Rat.cast_add]
    exact le_add_of_nonneg_right (by split; exact z; simp)
  have easier (x) : due Q r x ≤ due Q p x :=
    sub_le_sub_left (bill_mono grow x) _
  refine ⟨ha.meas,ha.size,ha.mass,?_,fun x hx => (easier x).trans (ha.active x hx)⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (setIntegral_mono (due_int Q r).integrableOn (due_int Q p).integrableOn easier)
    (by norm_num)) ha.bad

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
