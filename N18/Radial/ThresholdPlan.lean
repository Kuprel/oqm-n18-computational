import N18.Radial.ThresholdAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def Invariant (L : Frame) (f : Pair → ℝ) :=
  ∀ x y, f (liftFrame L x,liftFrame L y) = f (x,y)

namespace Axial
variable {L : Frame} (h : Axial L)
include h

theorem patch (q : Patch) (k : Bool) : Invariant L (q.offer k) := by
  rintro ⟨⟨R,s⟩,b⟩ ⟨⟨S,a⟩,c⟩
  have e (R S : Frame) :
      q.offer k (((R,s),b),((S,a),c)) = q.offer k (send a c (R,S)) := by
    simp [Patch.offer,Patch.event,send,Set.indicator]
  unfold liftFrame
  simp only [e,Patch.offer_at,Patch.density,h.fixed,h.angular]

theorem patches (k : Bool) (ps : List Patch) : Invariant L (density k ps) := by
  intro x y
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [density,density,h.patch q k,ih]

theorem innerPlan (p : ℝ) : Invariant L (Offers.plan p) := by
  intro x y
  unfold Offers.plan left right
  rw [h.patches,h.patches]

theorem outerPlan (p : ℝ) : Invariant L (Bridge.plan p) := by
  intro x y
  unfold Bridge.plan left Bridge.right
  rw [h.patches,h.patches]

end Axial

theorem Invariant.mask {L : Frame} {f : Pair → ℝ} (h : Invariant L f) :
    Invariant L (masked f) := by
  intro x y
  have he : liftFrame L x ∈ isNorth ↔ x ∈ isNorth := Iff.rfl
  by_cases hx : x ∈ isNorth
  · rw [masked,indicator_of_mem (show (liftFrame L x,liftFrame L y) ∈
        {z : Pair | z.1 ∈ isNorth} from he.mpr hx),
      indicator_of_mem (show (x,y) ∈ {z : Pair | z.1 ∈ isNorth} from hx),h]
  · rw [masked,indicator_of_notMem (show (liftFrame L x,liftFrame L y) ∉
        {z : Pair | z.1 ∈ isNorth} from mt he.mp hx),
      indicator_of_notMem (show (x,y) ∉ {z : Pair | z.1 ∈ isNorth} from hx)]

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
