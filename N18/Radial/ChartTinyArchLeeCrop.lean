import N18.Radial.ChartTinyArchLeeCost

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

theorem funded_cross {K' : Bank.Rates} {Q : Scenario} {A : Set Table} {K : Bank.Rates} {U : Cells}
    {p : Pair} {u : Values} (ha : Obstruction K' (net Q p) A)
    (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (hc : ∀ i, 0 ≤ vector u i) :
    Obstruction K' (net Q (p.funded (contract U u))) A := by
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
namespace Downwind
open Arch.Directed

theorem crop {ps : List Patch} {r : ℝ} {Q : Scenario} {p : Arch.Directed.Pair} {A : Set Table}
    {K : Bank.Rates} (hm : Measurable Q.f)
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule (Bank.both r ps) i j ≤ K i j)
    (h : Obstruction (Bank.both r ps) (net Q p) A)
    (ha : ∀ᵐ x ∂tableLaw.restrict A, sheltered x) :
    ∃ B ⊆ A, Obstruction K (net Q p) B := by
  have hk (i j) := (rule_nn hn i j).trans (hu i j)
  obtain ⟨B,hb,hb',bad,act⟩ := trim_bad mark_nn mark_meas mark_int hk hs
    (net_meas hm p) (net_int Q p) h.meas
    (h.bad.trans_le (support_price hn hs hu ha))
  have sub := Set.preimage_mono (f := northTag) hb
  refine ⟨B,hb,hb',?_,(measureReal_mono sub).trans h.mass,bad,act⟩
  exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
    (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans h.size

end Downwind
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
