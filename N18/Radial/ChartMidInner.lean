import N18.Radial.ChartMidProfiles

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chord

def InnerRows :=
  FineRows false 1500 2000 (0::fineLow) ∧ RimRows 1500 2000 ∧
  FifthRows 2000 2500 ∧ FifthPoleRows 2000 2500 ∧
  PolarRows 2500 8500 ∧ QuarterRows 2500 3000 ∧
  EquatorialRows 3000 4500 ∧ RegularRows 4500 8500 ∧
  FineRows false 8500 9000 (0::fineLow) ∧ FineRows true 8500 9000 (990000::fineHigh)

theorem InnerRows.valid (h : InnerRows) : Curvature.InnerNodes := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := h
  intro E hE he
  change Curvature.Readings (reading false false E) (reading false true E)
  have hl : massAt 1500 ≤ NorthSize.q (northTag ⁻¹' E) := by
    norm_num [massAt]
    exact he.1
  have hr : NorthSize.q (northTag ⁻¹' E) ≤ massAt 9000 := by
    norm_num [massAt]
    exact he.2
  rcases le_total (NorthSize.q (northTag ⁻¹' E)) (massAt 2000) with h₂|h₂
  · exact .inr (.inr ⟨a.valid hE ⟨hl,h₂⟩,.inr (b.valid hE ⟨hl,h₂⟩)⟩)
  rcases le_total (NorthSize.q (northTag ⁻¹' E)) (massAt 2500) with h₃|h₃
  · exact .inr (.inl ⟨c.valid hE ⟨h₂,h₃⟩,d.valid hE ⟨h₂,h₃⟩⟩)
  rcases le_total (NorthSize.q (northTag ⁻¹' E)) (massAt 8500) with h₄|h₄
  · refine .inl ⟨?_,e.valid hE ⟨h₃,h₄⟩⟩
    rcases le_total (NorthSize.q (northTag ⁻¹' E)) (massAt 3000) with h₅|h₅
    · exact .inr (.inr (f.valid hE ⟨h₃,h₅⟩))
    rcases le_total (NorthSize.q (northTag ⁻¹' E)) (massAt 4500) with h₆|h₆
    · exact .inl (g.valid hE ⟨h₅,h₆⟩)
    · exact .inr (.inl (i.valid hE ⟨h₆,h₄⟩))
  · exact .inr (.inr ⟨j.valid hE ⟨h₄,hr⟩,.inl (k.valid hE ⟨h₄,hr⟩)⟩)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
