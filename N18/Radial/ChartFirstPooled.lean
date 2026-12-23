import N18.Radial.ChartFirstCombined

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled

variable {n s l q γ : ℕ} {η : ℚ}
    {A : Fixed.ArrayK} {r : ℝ} {ps : List Offers.Patch}
    {F : Field} {E : Set Table}


def verify (X : Base.Data (design s)) (P : Fast.Sheet (n+1)) (A : Fixed.ArrayK)
    (extra : Bool) (depth l q γ : ℕ) (η : ℚ) :=
  let L := design s
  let D := Fast.board L
  Pooled.score (r:=L.rows) (k:=L.cols) D (allowance D) (Base.vertical L)
    (Fast.formMarket A) X P extra depth q (Fast.Word.encode (Pay.ratio γ)) (fits s l γ η)

theorem verify_ok {X : Base.Data (design s)} {P : Fast.Sheet (n+1)} {extra : Bool} {depth : ℕ}
    (hs : 0 < s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Offers.Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hl : Base.Lower (design s) (Base.read (design s) X) F)
    (hg : verify X P A extra depth l q γ η = true)
    (ha : MeasurableSet E) (hw : NorthSize.q (Offers.northTag ⁻¹' E) ∈ Icc (rad l) (rad q)) :
    deficit ps r F E ≤ -(η:ℝ) := by
  erw [verify,score_eq (r:=(design s).rows) (k:=(design s).cols)] at hg
  exact priced _ hs h hr hp hi hu hg ha hw (charged _ X _ _ _ P hl hi E)

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
