import N18.Radial.ChartMidOrbit
import N18.Radial.ChartMidStationsProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (at4)

namespace Compass

def aim (U : Focus) : Orbit.Aim := ⟨U.field,U.a,U.b⟩

theorem take_eq (U : Focus) (x y : Stations.Band) (R : Fast.Four Role) :
    Orbit.take weights (aim U) x y R = Stored.take U (arc x) (arc y) R := rfl

theorem joined_eq (J : Shelf.Guide) (U : Focus) (x y : Stations.Band) :
    Orbit.joined weights J (aim U) x y = Radii.joined J U (arc x) (arc y) := by
  simp only [Orbit.joined,Radii.joined,take_eq]
  rfl

theorem fold_eq (J : Shelf.Guide) (U : Focus) (n : ℕ) (x y : Stations.Tree) :
    Orbit.fold weights J (aim U) n x y = Radii.fold J U n (tree x) (tree y) := by
  induction n generalizing x y with
  | zero => simp only [Orbit.fold,Radii.fold,root_eq,joined_eq]
  | succ n ih =>
    simp only [Orbit.fold,Radii.fold,root_eq,low_eq,high_eq,joined_eq,ih]
    rfl

theorem check_eq (a : ℤ) (D : Fast.Four Summary) :
    Orbit.check a D = decide (∀ s : Fast.Pair, Sector.admissible a (at4 D s).matrix) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Orbit.check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ ⟨p,q⟩
    cases p <;> cases q <;> assumption
  · exact fun h => ⟨⟨⟨h _,h _⟩,h _⟩,h _⟩

def card (J : Shelf.Guide) (U : Focus) (n : ℕ) (x y : Stations.Tree) : Quilt.ChartBox :=
  let t := Orbit.card weights J (aim U) n x y
  ⟨t.1,t.2⟩

theorem card_eq (J : Shelf.Guide) (U : Focus) (n : ℕ) (x y : Stations.Tree) :
    card J U n x y = Radii.card J U n (tree x) (tree y) := by
  simp only [card,Orbit.card,Radii.card,check_eq,fold_eq,root_eq]
  rfl

end Compass

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
