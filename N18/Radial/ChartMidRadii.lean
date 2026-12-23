import N18.Radial.ChartMidGram
import N18.Radial.ChartMidBand

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


structure Radius {k : ℕ} (U : Rect 88 k) (b : V 88) (R L : ℝ) : Prop where
  positive : 0 ≤ L
  bound : 0 ≤ R
  rows : ∀ i, ∑ j, |Moment.image moment U i j| ≤ L
  linear : normSq (pull U (center total b)) + L ≤ R^2
  square : 4 * normSq (pull U (center total b)) * L ≤
    (R^2 - normSq (pull U (center total b)) - L)^2

theorem Radius.valid {k : ℕ} {U : Rect 88 k} {b : V 88} {R L : ℝ}
    (h : Radius U b R L) (B : Set Table) (hb : MeasurableSet B) :
    Real.sqrt (normSq (pull U (cut B - b))) ≤ R := by
  obtain ⟨p,q,r,u,v⟩ := h
  rw [← cut_total] at u v
  exact radius_bound vector_finite second table_mass p q r u v hb

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
