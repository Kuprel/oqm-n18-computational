import N18.Radial.ChartFirstFinance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


variable {n s l q γ : ℕ} {η : ℚ}
    {A : Fixed.ArrayK} {r : ℝ} {ps : List Offers.Patch}
    {F : Field} {E : Set Table}

theorem spacing (hs : 0 < s) (i : Fin 13) : (design s).dy i ≤ rad s :=
  Lattice.resolution hs (Fixed.Circle.span_ok (Chart.Lattice.tick_ok i.val)
    (Chart.Lattice.tick_ok (i.val+1)))

/-- A single check supports arbitrary measurable cuts in the indicated size
range, including the case of zero discount and zero margin. -/
theorem priced (B : Book n) (hs : 0 < s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Offers.Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hg : B.verify (allowance (Fast.board (design s))) (Fast.formMarket A) q (fits s l γ η) = true)
    (ha : MeasurableSet E) (hw : NorthSize.q (Offers.northTag ⁻¹' E) ∈ Icc (rad l) (rad q))
    (hz : Step (Book.empty n) B (selected (design s) E)
      (∫ x in E, net (design s) F (rad γ) x ∂tableLaw)) :
    deficit ps r F E ≤ -(η:ℝ) := by
  obtain ⟨hn,hf⟩ := verification (design s) B q hg
  refine receipt_deficit (design s) h (spacing hs) ha ?_ hr hp hi hu
    (show 0 ≤ rad γ by unfold rad; positivity)
    (fits_ok hf) (limit_ok (design s) h (quantize_ok q)) (price_bound (design s) B h q)
    (hz.finish _ hn)
  rwa [sub_add_cancel]

namespace Base

def verify (X : Data (design s)) (P : Fast.Sheet (n+1)) (A : Fixed.ArrayK)
    (extra : Bool) (depth l q γ : ℕ) (η : ℚ) :=
  let B := (prepare (design s) X γ extra depth).collect P
  B.verify (allowance (Fast.board (design s))) (Fast.formMarket A) q (fits s l γ η)

theorem verify_ok {X : Data (design s)} {P : Fast.Sheet (n+1)} {extra : Bool} {depth : ℕ}
    (hs : 0 < s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Offers.Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hl : Lower (design s) (read (design s) X) F)
    (hg : verify X P A extra depth l q γ η = true)
    (ha : MeasurableSet E) (hw : NorthSize.q (Offers.northTag ⁻¹' E) ∈ Icc (rad l) (rad q)) :
    deficit ps r F E ≤ -(η:ℝ) :=
  priced _ hs h hr hp hi hu hg ha hw (charged _ X _ _ _ P hl hi E)

end Base

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
