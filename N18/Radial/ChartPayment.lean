import N18.Radial.ChartCost

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

variable {R : Type} [Fintype R] [LinearOrder R] (A : ArrayK) (q : ℤ)
    (S : L.Sites → Share R) (V : R → Bank.Axis → ℤ)

structure Controls : Prop where
  good : valid L S
  nn : ∀ k i, 0 ≤ V k i
  bounds : ∀ k i, price L A q S k i ≤ V k i

variable {r : ℝ} {ps : List Patch} (h : Matrix A r ps)
    {δ : ℝ} (hq : δ ≤ mass q)

include h hq

theorem paid (c : Controls L A q S V) {m : L.Sites → ℝ}
    (pay : ∀ p, convertUnits (numerator L S V p) ≤ m p) :
    Under L.columns L.payload δ r ps m := by
  apply under_of_ceiling (a:=assigned L S c.good) (D:=moments L S)
    (z:=fun i => real (limit L A q i)) (v:=fun j i => real (V j i))
  refine ⟨system L h,charged L S h c.good hq,?_,?_⟩
  · exact fun j i => (price_ok L A q S h j i).trans (real_le (c.bounds _ _))
  · intro p
    exact (cost_ok L S V h c.nn (fun _ _ => le_rfl) c.good p).trans (pay p)

theorem ceiling (c : Controls L A q S V) (m : L.Sites → ℤ)
    (enough : ∀ p, numerator L S V p ≤ m p * L.weight57 p) :
    Under L.columns L.payload δ r ps (fun p => real (m p) * L.weight p) := by
  apply paid L A q S V h hq c
  intro p
  rw [weight_eq,← convert_mul]
  exact convert_le (enough p)

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
