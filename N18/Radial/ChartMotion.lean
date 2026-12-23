import N18.Radial.ChartSpeedLimit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


variable (h : D.Narrow) {v w : Point} (hv : v ∈ cube Pair) (hw : w ∈ cube Pair)
    {dc dθ : ℝ} (hc : |D.c.val w-D.c.val v| ≤ dc) (ht : |D.θ.val w-D.θ.val v| ≤ dθ)

include h hv hw hc ht

theorem motion_bound :
    ((D.U a).val w-(D.U a).val v)^2 + ((D.H a).val w-(D.H a).val v)^2 ≤
      ((dc+dθ)*100/93)^2 := by
  apply Distance.bound (D.U_ok a h.good) (D.H_ok a h.good) hv hw (ω := D.speed a)
  · intro z hz
    exact (D.speed_le a h hz v w).trans (by linarith only [hc,ht])
  · exact fun _ hz => D.unit a h.good hz
  · exact fun _ hz => D.U_grad a h.good hz
  · exact fun _ hz => D.H_grad a h.good hz

theorem move_U : |(D.U a).val w-(D.U a).val v| ≤ (dc+dθ)*100/93 := by
  have hr : 0 ≤ (dc+dθ)*100/93 :=
    by linarith only [(abs_nonneg _).trans hc,(abs_nonneg _).trans ht]
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (D.motion_bound a h hv hw hc ht)

theorem move_H : |(D.H a).val w-(D.H a).val v| ≤ (dc+dθ)*100/93 := by
  have hr : 0 ≤ (dc+dθ)*100/93 :=
    by linarith only [(abs_nonneg _).trans hc,(abs_nonneg _).trans ht]
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (D.motion_bound a h hv hw hc ht)

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
