import N18.Radial.ChartTinyArchPrism
import N18.Radial.ChartTinyDeltaUpfront

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
open Credit

theorem funded_split (Q : Scenario) (p : Pair) (v : Values) :
    remainder (Upfront.late v) (net Q (p.funded v)) = remainder v (net Q p) := by
  have add (u : Values) (i : Axis) :
      vector (Upfront.early u v) i + vector (Upfront.late v) i = vector u i + vector v i := by
    simp only [Upfront.early,Upfront.late,vector_create,entry_face,Rat.cast_add]
    split <;> simp [vector]
  have ag (i : Axis) : person (p.funded v) i + vector (Upfront.late v) i =
      person p i + vector v i := by
    simp only [person,TinyNative.Delta.Directed.Pair.funded]
    split <;> exact add _ _
  funext x
  simp only [remainder,net,sub_sub,bill,← Finset.sum_add_distrib,← mul_add,ag]

theorem funded_weaker {Q : Scenario} {A : Set Table} {K : Bank.Rates} {U : Cells}
    {p : Pair} {u : Values} (ha : Obstruction K (net Q p) A)
    (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (hc : ∀ i, 0 ≤ vector u i) :
    Obstruction K (net Q (p.funded (contract U u))) A := by
  let r := p.funded (contract U u)
  have grow (w : Values) (i : Axis) : vector w i ≤ vector (Upfront.early w (contract U u)) i := by
    have z : 0 ≤ vector (contract U u) i := by
      rw [quote_eq hu hs h]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hk i j) (hc j)
    simp only [Upfront.early,vector_create,entry_face,Rat.cast_add]
    exact le_add_of_nonneg_right (by split; exact z; simp)
  have hg (i : Axis) : person p i ≤ person r i := by
    simp only [person,r,TinyNative.Delta.Directed.Pair.funded]
    split <;> exact grow _ _
  have easier (x) : net Q r x ≤ net Q p x :=
    sub_le_sub_left (bill_mono hg x) _
  refine ⟨ha.meas,ha.size,ha.mass,?_,fun x hx => (easier x).trans (ha.active x hx)⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (setIntegral_mono (net_int Q r).integrableOn (net_int Q p).integrableOn easier)
    (by norm_num)) ha.bad

end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
