import N18.Radial.LongitudeSum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

/-- A nonnegative coefficient representation of the reflected pair law. -/
def cost (r : ℝ) (ps : List Patch) (X : Coords) (d : Table → ℝ) : ℝ :=
  let g (x : Table) := blend r (localPrice true X lowPairs x) (localPrice false X ps x)
  let side (s b : Bool) := ∫ S, max 0 (g (tag s b S) - d (tag s b S)) ∂uniform
  blend r (localTotal true X lowPairs) (localTotal false X ps) +
    side false true + (side true false + side false false)

theorem cost_eq (p : ℝ) (d : Table → ℝ) {E : Set Frame}
    (hm : MeasurableSet E) (he : Threshold.flip ⁻¹' E = E) :
    budget p (Node.coord E) d = cost (interpolation p) highPairs (coordinates E) d := by
  have a := ((Bool.and_eq_true _ _).mp low_check).1
  have b := ((Bool.and_eq_true _ _).mp high_check).1
  simp only [budget,rest,quoteAt,selfPrice,cost,localPrice_eq hm he a,
    localPrice_eq hm he b,localTotal_eq hm he a,localTotal_eq hm he b]

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

theorem cost_eq (p : ℝ) (d : Table → ℝ) {E : Set Frame}
    (hm : MeasurableSet E) (he : Threshold.flip ⁻¹' E = E) :
    budget p (Node.coord E) d = cost (t p) outerPairs (coordinates E) d := by
  have a := ((Bool.and_eq_true _ _).mp low_check).1
  have b := ((Bool.and_eq_true _ _).mp outer_check).1
  simp only [budget,rest,quoteAt,selfPrice,cost,localPrice_eq hm he a,
    localPrice_eq hm he b,localTotal_eq hm he a,localTotal_eq hm he b]

end Bridge
end
end N18.Interpolation.LabelLaw.Ball
