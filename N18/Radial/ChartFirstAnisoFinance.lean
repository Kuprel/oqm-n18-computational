import N18.Radial.ChartFirstDeficit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Anisotropic

open Mesh Chart.Lattice Finset Bank Pay Fast.Refine

/-- Select the longitude spacing independently of the latitude bands. -/
def grid (s w : ℕ) : Layout where
  rows := (design s).rows
  cols := (design w).cols
  rp := (design s).rp
  cp := (design w).cp

theorem spacing {s : ℕ} (w : ℕ) (hs : 0 < s) (i : Fin 13) :
    (grid s w).dy i ≤ rad s := First.spacing hs i

variable {n s l q γ : ℕ} {η : ℚ} {A : Fixed.ArrayK} {r : ℝ}
    {ps : List Offers.Patch} {F : Field} {E : Set Table}

/-- Only the latitude mesh enters the normalized size estimate. -/
theorem priced (L : Layout) (B : Book n) (hs : ∀ i, L.dy i ≤ rad s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Offers.Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hg : B.verify (allowance (Fast.board L)) (Fast.formMarket A) q (fits s l γ η) = true)
    (ha : MeasurableSet E) (hw : NorthSize.q (Offers.northTag ⁻¹' E) ∈ Icc (rad l) (rad q))
    (hz : Step (Book.empty n) B (selected L E) (∫ x in E, net L F (rad γ) x ∂tableLaw)) :
    deficit ps r F E ≤ -(η:ℝ) := by
  obtain ⟨hn,hf⟩ := verification L B q hg
  refine receipt_deficit L h hs ha ?_ hr hp hi hu (show 0 ≤ rad γ by unfold rad; positivity)
    (fits_ok hf) (limit_ok L h (quantize_ok q)) (price_bound L B h q) (hz.finish _ hn)
  rwa [sub_add_cancel]

end Chart.First.Anisotropic
end
end N18.Interpolation.LabelLaw.Ball
