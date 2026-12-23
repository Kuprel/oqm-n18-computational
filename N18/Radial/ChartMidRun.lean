import N18.Radial.ChartMidSite
import N18.Radial.ChartInnerNodes
import N18.Radial.ChartCurvatureOuterGrid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chord

def massAt (q : ℕ) := (q:ℝ)/10000

/-- A request includes its mass interval. Distinct intervals at the same
tilt need not use the same number of quadrature cells. -/
def Site.Check (s : Site) (a b : ℕ) (η : ℝ) :=
  ∃ h : s.Valid, ∀ q ∈ Icc (massAt a) (massAt b), (s.surface h).Band q η

def Run (w p : Bool) (a b c d : ℕ) (ks : List ℕ) :=
  ∀ i ∈ ks, Site.Check ⟨w,p,c,i⟩ a b (1/(d:ℝ))

def Rim (a b c z : ℕ) (ks : List PolePoint) :=
  ∀ i ∈ ks, Site.Check ⟨false,true,c,i.1⟩ a b
    (1/200000 + ((z:ℝ)/1000000)^2 + ((i.2:ℝ)/1000000)^2)

def reading (w p : Bool) (A : Set Table) :=
  Middle.row (Site.final w) (Site.endpoint w) (Site.patches w) A (Site.initial p)

variable {A : Set Table} {a b c d i : ℕ} {w p : Bool} {z : ℕ}
  {η r : ℝ} (ha : MeasurableSet A)
  (hm : NorthSize.q (northTag ⁻¹' A) ∈ Icc (massAt a) (massAt b))

include ha hm

theorem Site.Check.valid (h : Site.Check ⟨w,p,c,i⟩ a b η) :
    reading w p A (Mesh.rad c) (angle i) ≤ -η := by
  obtain ⟨hs,h⟩ := h
  rw [reading,Middle.row_eq hs.2]
  exact (h _ hm).valid ha

theorem Run.nodes {ks : List ℕ} (h : Run w p a b c d ks) (e : Mesh.rad c = r) :
    Nodes (reading w p A r) (1/(d:ℝ)) ks := by
  rw [← e]
  exact fun i hi => (h i hi).valid ha hm

theorem Rim.nodes {ks : List PolePoint} (h : Rim a b c z ks) (e : Mesh.rad c = r) :
    poleMargins (reading false true A r) (-1/200000 - ((z:ℝ)/1000000)^2) ks := by
  rw [← e]
  intro j hj
  exact ((h j hj).valid ha hm).trans_eq (by ring)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
