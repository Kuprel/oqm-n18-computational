import N18.Majority.Tangent

/-! # Computing the signed moment without differentiating the sign function -/
noncomputable section
namespace N18.Majority
open Real

theorem vanish_tangent {x y : ℝ} (hy : 0 ≤ y) (h : ∀ r : ℝ, r*x ≤ r^2*y) : x = 0 := by
  let r := x/(y+1)
  have e : r*(y+1) = x := div_mul_cancel₀ _ (by linarith)
  have b := h r
  rw [← e] at b
  have k : r = 0 := by nlinarith only [b]
  rw [k,zero_mul] at e
  exact e.symm

namespace BeamForm
variable (A B : BeamForm)

theorem length_sq (A : BeamForm) : A.length^2 = A.x^2+A.y^2+A.z^2 :=
  sq_sqrt (by positivity)

theorem translate_sq (r : ℝ) : (A.translated B r).length^2 =
    B.length^2 + 2*r*A.inner B + r^2*A.length^2 := by
  simp only [length_sq,translated,inner]
  ring

theorem signed_mean (hB : B.length=1) : A.score B = A.inner B / 2 := by
  apply sub_eq_zero.mp
  apply vanish_tangent (y:=A.length^2/4) (by positivity)
  intro r
  have t := A.tangent B r
  have e := A.translate_sq B r
  rw [hB] at t e
  nlinarith only [t,e,sq_nonneg ((A.translated B r).length - 1)]

theorem unsigned_mean :
    wholeNorth (fun z θ => max (A.val z θ) 0) +
      wholeSouth (fun z θ => max (-A.val z θ) 0) = A.length/2 := by
  have h : wholeSouth (fun z θ => max (-A.val z θ) 0) =
      wholeNorth (fun z θ => max (-A.val z θ) 0) :=
    equal_halves A.clipped_continuous.continuousOn
  rw [h,← wholeNorth_add,← A.value_mean]
  have k (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
    rcases le_total x 0 with e|e
    · rw [abs_of_nonpos e,max_eq_right e,max_eq_left (neg_nonneg.mpr e),zero_add]
    · rw [abs_of_nonneg e,max_eq_left e,max_eq_right (neg_nonpos.mpr e),add_zero]
  simp only [k]

#print axioms signed_mean
end BeamForm
end N18.Majority
