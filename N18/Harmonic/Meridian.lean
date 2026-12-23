import N18.Harmonic.Density
/-!
# Reflection across the meridian through a chosen transverse axis
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Az
variable (A : Az)

def meridian : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ Radial.vec A.ortho.axial).reflection.trans (LinearIsometryEquiv.neg ℝ)

theorem meridian_twice (x : E) : A.meridian (A.meridian x) = x := by
  let L := (ℝ ∙ Radial.vec A.ortho.axial).reflection
  change -(L (-(L x))) = x
  rw [map_neg,neg_neg]
  exact Submodule.reflection_reflection _ _

theorem meridian_lin (u : Direction) (x : E) :
    lin u (A.meridian x) = lin u x - 2 * lin A.ortho.axial x * dot u A.ortho.axial := by
  have hn (y : E) : lin u (-y) = -lin u y := by rw [lin,lin,inner_neg_right]
  change lin u (-((ℝ ∙ Radial.vec A.ortho.axial).reflection x)) = _
  rw [hn,reflect_lin,neg_sub]

theorem meridian_height (x : E) : height (A.meridian x) = height x := by
  rw [height,height,A.meridian_lin,LinearIsometryEquiv.norm_map]
  simp [dot,pole,axial]

theorem meridian_Z (x : E) : Z (A.meridian x) = Z x := by rw [Z,Z,A.meridian_height]
theorem meridian_Y (x : E) : Y (A.meridian x) = Y x := by rw [Y,Y,A.meridian_Z]
theorem meridian_shell (x : E) (k : K) : shell (A.meridian x) k = shell x k := by
  rw [shell,shell,length_iso,meridian_Z]

theorem charge_eq (x : E) : A.lin2 x = charge A.axial x := by
  rw [linear_charge]
  simp [lin2,axial]

theorem meridian_cs (x : E) : A.cs (A.meridian x) = A.cs x := by
  have d : dot A.axial A.ortho.axial = 0 := by simp [dot,axial,ortho];ring
  rw [cs,cs,A.meridian_height,A.meridian_Y,length_iso,A.charge_eq,A.charge_eq,charge,charge,
    radial,radial,A.meridian_lin,LinearIsometryEquiv.norm_map,d,mul_zero,sub_zero]

theorem meridian_sn (x : E) : A.sn (A.meridian x) = -A.sn x := by
  rw [sn,sn,cs,cs,A.meridian_height,A.meridian_Y,length_iso,A.ortho.charge_eq,
    A.ortho.charge_eq,charge,charge,radial,radial,A.meridian_lin,LinearIsometryEquiv.norm_map,
    dot_self]
  ring

theorem meridian_wave (x : E) : A.wave (A.meridian x) = A.wave x := by
  rw [wave,wave,A.meridian_cs,A.meridian_sn,neg_sq]

theorem meridian_cross (x : E) : A.cross (A.meridian x) = -A.cross x := by
  rw [cross,cross,A.meridian_cs,A.meridian_sn,mul_neg]

end Az

theorem Axis.meridian_need {u : Direction} (a : Axis u) (p : ℝ) (j : Bool) (x : E) :
    need p u j (a.A.meridian x) = need p u j x := by
  rw [need_formula a,need_formula a,length_iso,a.A.meridian_Z,a.A.meridian_Y,a.A.meridian_cs]

#print axioms Axis.meridian_need
end N18.Harmonic
