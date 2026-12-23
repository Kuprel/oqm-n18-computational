import N18.Radial.ChartMidMeridianParkPaid
import N18.Radial.ChartMidMeridianSprout

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open N18.Radial.TinyNative.Delta.Meridian.Sprout

def tag (B : Patch) : Sprout.Parcel := ⟨B.cell,B.F.n⟩

private theorem filter_flat {α β γ : Type} (l : List α) (f : α → List β) (j : β → Option γ) :
    (l.flatMap f).filterMap j = l.flatMap (fun a => (f a).filterMap j) := by
  induction l <;> simp_all

private theorem map_before {α β γ : Type} (l : List α) (f : α → β) (j : β → Option γ) :
    (l.map f).filterMap j = l.filterMap (fun a => j (f a)) := by
  induction l <;> simp_all [List.filterMap_cons]

theorem parcels_eq (g : Base) (W : Walk) :
    parcels g (tracks W) = ((pieces W).filter (enabled · g)).map tag := by
  let f := fun B : Patch => if enabled B g then some (tag B) else none
  have hs : parcels g (tracks W) = (pieces W).filterMap f := by
    simp only [parcels,tracks,List.flatMap_map,pieces,filter_flat,map_before]
    congr 1
    funext a
    congr 1
    funext F
    simp only [posted,Arch.Fleet.ring_eq,Arch.Fleet.arcs_eq,
      Quick.arcRow,map_before]
    rfl
  rw [hs]
  generalize pieces W = L
  induction L with
  | nil => rfl
  | cons B L ih =>
    rw [List.filterMap_cons,ih]
    cases he : enabled B g <;> simp [f,he]

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
end
end N18.Interpolation.LabelLaw.Ball
