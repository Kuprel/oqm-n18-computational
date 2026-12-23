import N18.Radial.ChartProjectionHess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Distance


theorem norm_sq (w v : Direction) : ‖vec w-vec v‖^2 = 2-2*dot w v := by
  rw [norm_sub_sq_real,vec_inner,vec_norm,vec_norm]
  ring

theorem components (w v : Direction) : ‖vec w-vec v‖^2 =
    (w.x-v.x)^2+(w.y-v.y)^2+(w.z-v.z)^2 := by
  rw [norm_sq,dot]
  linear_combination -w.unit - v.unit

theorem project (w v : Direction) {r : ℝ} (h : ‖vec w-vec v‖ ≤ r) :
    |w.z-v.z| ≤ r*Real.sqrt (1-v.z^2)+r^2/2 := by
  have t := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sq] at t
  have u := (dot_bounds w v).2
  have a : 1-dot w v^2 ≤ r^2 := by linarith only [sq_nonneg (1-dot w v),t]
  have b : |w.z-v.z*dot w v| ≤ r*Real.sqrt (1-v.z^2) := by
    have hr : 0 ≤ r := (norm_nonneg _).trans h
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs,mul_pow,Real.sq_sqrt (radius_sq v)]
    linarith only [gram w v,mul_le_mul_of_nonneg_right a (radius_sq v)]
  have e : |v.z*(dot w v-1)| ≤ r^2/2 := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr u)]
    apply (mul_le_of_le_one_left (by linarith only [u]) (abs_le.mpr v.z_bounds)).trans
    linarith only [t]
  rw [show w.z-v.z = (w.z-v.z*dot w v)+v.z*(dot w v-1) by ring]
  exact (abs_add_le _ _).trans (add_le_add b e)

end Distance
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
