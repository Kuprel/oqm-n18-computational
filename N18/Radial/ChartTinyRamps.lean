import N18.Radial.ChartTinyRates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real Mesh


/-- Two affine response branches. The first has positive radial slope.
The second accounts for the additional demand below the breakpoint. -/
def ramps (a b z y : ℝ) :=
  a*max 0 (y+z) + b*max 0 (z-y)

theorem ramps_same {a : ℝ} (ha : 0 ≤ a) (z y : ℝ) :
    a*max (2*z) (y+z) ≤ ramps a a z y := by
  unfold ramps
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) ha
  · linarith only [le_max_right (0:ℝ) (y+z),le_max_right (0:ℝ) (z-y)]
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))

theorem ramp_le {a A : ℝ} (u : ℝ) (h : 0 < u → a ≤ A) :
    a*max 0 u ≤ max 0 (u*A) := by
  rcases le_or_gt u 0 with h'|h'
  · rw [max_eq_left h',mul_zero]
    exact le_max_left _ _
  rw [max_eq_right h'.le,mul_comm]
  exact (mul_le_mul_of_nonneg_left (h h') h'.le).trans (le_max_right _ _)

namespace Tilt
variable (T : Tilt) (C : Circle) (R : Frame) (b : Bool)

def radius := |T.xi R-C.root|
def offset := sign b * C.polarity * T.shift C R
def branch (a : Bool) := sign b * C.polarity * T.eps R a * (T.xi R - C.root)

theorem branch_abs (a : Bool) : |T.branch C R b a| = T.radius C R := by
  unfold branch radius
  rw [abs_mul]
  have h : (sign b * C.polarity * T.eps R a)^2 = 1 := by
    simp only [mul_pow,sign_sq,C.polarity_sq,T.eps_sq,one_mul]
  rcases sq_eq_one_iff.mp h with e|e <;> simp [e]

theorem branch_neg (a : Bool) : T.branch C R b (!a) = -T.branch C R b a := by
  cases a <;> simp [branch,eps,sign]

theorem branch_exists : ∃ a, T.branch C R b a = T.radius C R := by
  rw [← T.branch_abs C R b true]
  rcases le_total 0 (T.branch C R b true) with e|e
  · exact ⟨true,(abs_of_nonneg e).symm⟩
  · exact ⟨!true,by rw [T.branch_neg,abs_of_nonpos e]⟩

theorem split_branch {a : Bool} (e : T.branch C R b a = T.radius C R)
    (hR : Interior R) (S : Source) {d : ℝ} (hd : d ≠ 0) :
    surface S.law d T.c T.t C.straight b (latitude R) (longitude R) =
      max 0 ((T.radius C R+T.offset C R b)*T.rate C R a S d) +
      max 0 ((T.offset C R b-T.radius C R)*T.rate C R (!a) S d) := by
  rw [T.surface_eq C R hR S hd b]
  have f (v : Bool) : sign b * (C.polarity * T.lead C R v * T.rate C R v S d) =
      (T.branch C R b v+T.offset C R b)*T.rate C R v S d := by
    unfold lead branch offset
    ring
  rw [f true,f false,← e]
  rw [sub_eq_add_neg,← T.branch_neg C R b a,add_comm (T.offset C R b)]
  cases a
  · exact add_comm _ _
  · rfl

theorem ramps_le {a : Bool} (e : T.branch C R b a = T.radius C R)
    (hR : Interior R) (S : Source) {d : ℝ} (hd : d ≠ 0)
    {u v : ℝ}
    (h₁ : 0 < T.radius C R + T.offset C R b → u ≤ T.rate C R a S d)
    (h₂ : 0 < T.offset C R b - T.radius C R → v ≤ T.rate C R (!a) S d) :
    ramps u v (T.offset C R b) (T.radius C R) ≤
      surface S.law d T.c T.t C.straight b (latitude R) (longitude R) := by
  rw [T.split_branch C R b e hR S hd]
  exact add_le_add (ramp_le _ h₁) (ramp_le _ h₂)

theorem flat_le (hR : Interior R) (S : Source) {d : ℝ} (hd : d ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ a, u ≤ T.rate C R a S d) :
    u * max (2*T.offset C R b) (T.radius C R + T.offset C R b) ≤
      surface S.law d T.c T.t C.straight b (latitude R) (longitude R) := by
  obtain ⟨a,he⟩ := T.branch_exists C R b
  exact (ramps_same hu _ _).trans (T.ramps_le C R b he hR S hd
    (fun _ => h a) (fun _ => h (!a)))

theorem north_offset : T.offset .axis R true = T.c * Hats.height R := by
  simp [offset,Circle.polarity,shift,Circle.root,sign]

theorem north_radius : T.radius .axis R = T.xi R := by
  simp [radius,Circle.root,abs_of_nonneg (T.xi_range R).1]

end Tilt

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
