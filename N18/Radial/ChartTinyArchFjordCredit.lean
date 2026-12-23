import N18.Radial.ChartTinyArchFjordCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed Credit

def Account (q : ℚ) (p r : Arch.Directed.Pair) := ∀ i, person r i ≤ (q:ℝ) * person p i

theorem account {q : ℚ} {p : Arch.Directed.Pair} (hq : 1 ≤ q) {K : Bank.Rates} {U : Cells} {u : Values}
    (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (hc : ∀ i, 0 ≤ vector u i) :
    Account q (p.funded (contract U u)) ((boost q p).funded (contract U u)) := by
  have mv (w : Values) (i : Axis) :
      vector (Upfront.early (amplify q w) (contract U u)) i ≤
        (q:ℝ)* vector (Upfront.early w (contract U u)) i := by
    have z : 0 ≤ vector (contract U u) i := by
      rw [quote_eq hu hs h]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hk i j) (hc j)
    simp only [Upfront.early,vector_create,entry_face,Rat.cast_add,amplify,entry_create,Rat.cast_mul]
    rw [mul_add]
    refine add_le_add le_rfl (le_mul_of_one_le_left ?_ (by exact_mod_cast hq))
    split
    · exact z
    simp
  intro i
  simp only [person,TinyNative.Delta.Directed.Pair.funded,boost]
  split <;> exact mv _ _

theorem lower {q : ℚ} {p r : Arch.Directed.Pair} (hq : 0 ≤ q) (hp : Account q p r)
    {y : Fast.Word} {X : Table}
    (hx : Phase.x X.1.1 ∈ Icc (rat y.a:ℝ) (rat y.b:ℝ)) (Q : Scenario) :
    Q.f X - q*bill mark (vector (p.rate y)) X ≤ net Q r X := by
  have hb := bill_mono hp X
  have hm := net_lower hx Q p
  rw [due,Arch.Directed.net,sub_le_sub_iff_left] at hm
  apply sub_le_sub_left
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (Rat.cast_nonneg.mpr hq)))
  simp only [bill,Finset.mul_sum,mul_left_comm,le_refl]

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
