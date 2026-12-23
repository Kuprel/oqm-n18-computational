import N18.Radial.ChartMotion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


open Distance
variable (h : D.Narrow) {v w : Point} (hv : v ∈ cube Pair) (hw : w ∈ cube Pair)

def rotation (x : Point) (hx : x ∈ cube Pair) (hh : D.Narrow) : Rotation :=
  ⟨(D.U a).val x,(D.H a).val x,D.unit a hh.good hx⟩

theorem X_rotate (x : Point) (hx : x ∈ cube Pair) (hh : D.Narrow) :
    (rotate (D.rotation a x hx hh) (D.α.val x) (D.φ.val x)).z = (D.X a).val x := rfl

include h hv hw

theorem move_X {dc dθ r l : ℝ} (hc : |D.c.val w-D.c.val v| ≤ dc)
    (ht : |D.θ.val w-D.θ.val v| ≤ dθ)
    (hb : 0 ≤ cos (D.α.val w)*cos (D.α.val v))
    (hl : cos (D.α.val w)*cos (D.α.val v) ≤ l^2) (hr : 0 ≤ r)
    (he : (D.α.val w-D.α.val v)^2+(l*(D.φ.val w-D.φ.val v))^2 ≤ r^2) :
    let ρ := (dc+dθ)*100/93+r
    |(D.X a).val w-(D.X a).val v| ≤ ρ*Real.sqrt (1-(D.X a).val v^2)+ρ^2/2 := by
  let R := D.rotation a v hv h
  let S := D.rotation a w hw h
  let p := rotate S (D.α.val w) (D.φ.val w)
  let q := rotate R (D.α.val w) (D.φ.val w)
  let t := rotate R (D.α.val v) (D.φ.val v)
  have h₁ : ‖vec p-vec q‖ ≤ (dc+dθ)*100/93 := by
    have hh : 0 ≤ (dc+dθ)*100/93 :=
      by linarith only [(abs_nonneg _).trans hc,(abs_nonneg _).trans ht]
    apply (sq_le_sq₀ (norm_nonneg _) hh).mp
    exact (temporal S R _ _).trans (D.motion_bound a h hv hw hc ht)
  have h₂ : ‖vec q-vec t‖ ≤ r := spatial_bound R hb hl hr he
  have ht' := dist_triangle (vec p) (vec q) (vec t)
  simp only [dist_eq_norm] at ht'
  exact project p t (ht'.trans (add_le_add h₁ h₂))

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
