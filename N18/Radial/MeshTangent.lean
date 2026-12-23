import N18.Radial.MosaicCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

theorem tangent {t u : ℝ} (ht : t ∈ Icc (0:ℝ) span) (hu : u ∈ Icc (0:ℝ) span) :
    cos t ≤ cos u - (t-u)*sin u := by
  rcases le_total u t with h|h
  · have ht' : Latitude u t := ⟨hu.1,h,ht.2⟩
    have w := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => sin u) (g := sin)
      h intervalIntegrable_const (continuous_sin.intervalIntegrable _ _)
      (fun _ hi => (ht'.sub hi).1.mono)
    rw [intervalIntegral.integral_const,smul_eq_mul,integral_sin] at w
    linarith
  · have ht' : Latitude t u := ⟨ht.1,h,hu.2⟩
    have w := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => sin u) (f := sin)
      h (continuous_sin.intervalIntegrable _ _) intervalIntegrable_const
      (fun _ hi => (ht'.sub hi).2.mono)
    rw [intervalIntegral.integral_const,smul_eq_mul,integral_sin] at w
    linarith

def arm (u v : ℝ) (t : ℝ) := (v-t)/(v-u)
def cap (u v : ℝ) :=
  |v-u| *cos u/2 - (v-u)*|v-u| *sin u/6

def linear (u t : ℝ) := cos u - (t-u)*sin u

def curve (u v t : ℝ) :=
  ((v-u)*cos u*(t-u)-(cos u+(v-u)*sin u)*(t-u)^2/2+sin u*(t-u)^3/3)/(v-u)

theorem curve_diff (u v t : ℝ) :
    HasDerivAt (curve u v) (arm u v t*linear u t) t := by
  have h := (hasDerivAt_id' t).sub_const u
  unfold curve arm linear
  convert (((h.const_mul ((v-u)*cos u)).sub
    (((h.pow 2).const_mul (cos u+(v-u)*sin u)).div_const 2)).add
    (((h.pow 3).const_mul (sin u)).div_const 3)).div_const (v-u) using 1
  all_goals first | rfl | ring

theorem arm_cont (u v : ℝ) : Continuous (arm u v) := by unfold arm; fun_prop
theorem linear_cont (u : ℝ) : Continuous (linear u) := by unfold linear; fun_prop

theorem arm_linear {u v : ℝ} (h : u ≠ v) :
    (∫ t in u..v, arm u v t * linear u t) = (v-u)*cos u/2 - (v-u)^2*sin u/6 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := curve u v)
    (fun t _ => curve_diff u v t) (((arm_cont _ _).mul (linear_cont _)).intervalIntegrable _ _)]
  have hd := sub_ne_zero.mpr h.symm
  unfold curve
  field_simp
  ring

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
