import N18.Majority.OfferedTablesLaw
import N18.Harmonic.DemandMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Alice's choice of frame and outcome

The tilt is nonnegative in the standard frame. We use the horizontal axis
of the steering vector for the rotation and reverse Alice's outcome code
when changing hemispheres.
-/
noncomputable section
namespace N18.Majority.OfferedFrame
open Harmonic (Az Axis orient orient_sq orient_mul)
open Real (cos sin arccos)

theorem phase (A : Az) : ∃ δ : ℝ, cos δ = A.a ∧ sin δ = A.b := by
  have h := A.unit
  have c := Real.cos_arccos (x:=A.a) (by nlinarith [sq_nonneg A.b])
    (by nlinarith [sq_nonneg A.b])
  have d : sin (arccos A.a) = |A.b| := by
    rw [Real.sin_arccos,show 1-A.a^2 = A.b^2 by linarith,Real.sqrt_sq_eq_abs]
  rcases le_total 0 A.b with h|h
  · exact ⟨arccos A.a,c,d.trans (abs_of_nonneg h)⟩
  · exact ⟨-arccos A.a,by rw [Real.cos_neg,c],by rw [Real.sin_neg,d,abs_of_nonpos h,neg_neg]⟩

def code (u : Direction) (α : Bool) := if 0 ≤ u.z then !α else α

theorem code_oriented (u : Direction) (α : Bool) (r : ℝ) :
    oriented (!(code u α)) r = sign α * orient u.z * r := by
  by_cases h : 0 ≤ u.z <;> cases α <;> simp [oriented,code,sign,orient,h]

theorem code_sum (u : Direction) (g : Bool → ℝ) :
    g (code u true) + g (code u false) = g true + g false := by
  by_cases h : 0 ≤ u.z <;> simp [code,h,add_comm]

theorem bob_length (v : Direction) (δ : ℝ) : (bobForm v δ).length = 1 := by
  have e : (bobForm v δ).x^2 + (bobForm v δ).y^2 + (bobForm v δ).z^2 = 1 := by
    simp only [bobForm]
    linear_combination v.unit + (v.x^2+v.y^2)*Real.sin_sq_add_cos_sq δ
  rw [BeamForm.length,e,Real.sqrt_one]

theorem flipped_length (B : BeamForm) : B.flipped.length = B.length := by
  simp only [BeamForm.length,BeamForm.flipped,neg_sq]

variable {u : Direction} (D : Axis u) (p : ℝ) (α : Bool)

def beam := aliceForm (bias p) (scale p) |u.z| D.h (code u α)

theorem beam_x : (beam D p α).x = sign α * orient u.z * (scale p * D.h) :=
  code_oriented _ _ _

theorem beam_z : (beam D p α).z = bias p + sign α * u.z := by
  have e : orient u.z * |u.z| = u.z := by
    rw [← orient_mul,← mul_assoc,← sq,orient_sq,one_mul]
  change bias p + oriented (!(code u α)) |u.z| = _
  rw [code_oriented,mul_assoc,e]

variable {δ : ℝ}
theorem beam_cos (hc : cos δ = D.A.a) :
    (beam D p α).x * cos δ = sign α * scale p * u.x := by
  rw [beam_x,hc]
  calc
    _ = sign α * scale p * orient u.z * (D.h * D.A.a) := by ring
    _ = _ := by
      rw [D.horizontal]
      linear_combination (sign α * scale p * u.x) * orient_sq u.z

theorem beam_sin (hs : sin δ = D.A.b) :
    (beam D p α).x * sin δ = -sign α * scale p * u.y := by
  rw [beam_x,hs]
  calc
    _ = sign α * scale p * orient u.z * (D.h * D.A.b) := by ring
    _ = _ := by
      rw [D.vertical]
      linear_combination -(sign α * scale p * u.y) * orient_sq u.z

theorem beam_length (hp : 1/2 < p) (hq : p < 1)
    (hc : cos δ = D.A.a) (hs : sin δ = D.A.b) :
    (beam D p α).length = den p u α := by
  have h := norm_identity hp hq u α
  rw [← beam_cos D p α hc,← beam_sin D p α hs,← beam_z D p α] at h
  have e : (beam D p α).x^2 + (beam D p α).y^2 + (beam D p α).z^2 = den p u α ^ 2 := by
    rw [show (beam D p α).y = 0 from rfl]
    linear_combination h - (beam D p α).x^2 * Real.sin_sq_add_cos_sq δ
  rw [BeamForm.length,e,Real.sqrt_sq (den_pos hp hq u α).le]

theorem beam_inner (hc : cos δ = D.A.a) (hs : sin δ = D.A.b) (v : Direction) :
    (beam D p α).inner (bobForm v δ) = bias p * v.z + sign α * correlation p u v := by
  simp only [BeamForm.inner,bobForm,beam_z,show (beam D p α).y = 0 from rfl]
  change _ = bias p * v.z + sign α * (u.z*v.z + scale p*(u.x*v.x-u.y*v.y))
  linear_combination v.x * beam_cos D p α hc + v.y * beam_sin D p α hs

theorem beam_flip (B : BeamForm) : (beam D p α).inner B.flipped = (beam D p α).inner B := by
  simp only [BeamForm.inner,BeamForm.flipped,show (beam D p α).y = 0 from rfl,zero_mul]

#print axioms beam_inner
#print axioms beam_length
end N18.Majority.OfferedFrame
