import N18.Radial.ChartAssembly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Real Mesh Mesh.Grid Phase Hats Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

theorem tangent {d : ℝ} (h : 0 ≤ d) (hi : d ≤ π/2) (hs : 2*sin d ≤ 1) :
    d ≤ sin d + min 1 (sin d + d)*d^2/8 := by
  have u : d ≤ 1 := by
    by_contra! k
    have g := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos] : -(π/2) ≤ (1:ℝ)) hi k.le
    linarith only [sin_ge_sub_cube (show (0:ℝ) ≤ 1 by norm_num),g,hs]
  have e : 2*sin d ≤ min 1 (sin d + d) :=
    le_min hs (by linarith only [sin_le h])
  have a := mul_le_mul_of_nonneg_right e (sq_nonneg d)
  have b := mul_le_mul_of_nonneg_right (sin_ge_sub_cube h) (sq_nonneg d)
  have c : 0 ≤ (2-d^2)*d^3 :=
    mul_nonneg (by nlinarith only [u,h]) (pow_nonneg h _)
  linarith only [a,b,c,sin_ge_sub_cube h]

theorem at_base {p : Tile} {V : Bool → Bool → ℝ} {R : Frame} (hR : p.owns R)
    (h : Interior R) {m r : ℝ} (hs : Knots 0 m r) (hm : 0 < m)
    (ha : p.a = 0) (hb : sin p.b ≤ m) {i : Slot}
    (hc : ∀ j k, p.capAt i 0 (p.b/m) j k ≤ V j k) :
    hat 0 m r (sin (latitude R)) * slot R i ≤ p.value V R := by
  obtain ⟨ht,hu⟩ := p.inside hR
  obtain ⟨h₀,h₁⟩ := Tile.height_bounds hR
  rw [ha,sin_zero] at h₀
  rw [hat_up hs hm ⟨h₀,h₁.trans hb⟩,h.regular,sub_zero,sub_zero]
  refine le_trans ?_ (Tile.cap_bound hR hc)
  refine Mesh.product (div_nonneg h₀ hm.le) (factor_nn _ _) ?_
    (factor_upper i p.horiz.le hu (p.lon_blend R).symm)
  have z := p.lat_blend R
  have k := (between p.lat.ord ht).1
  rw [z] at k
  have f := div_le_div_of_nonneg_right (sin_le (p.lat.lo.trans k)) hm.le
  rw [ha] at z
  refine f.trans_eq ?_
  rw [← z]
  unfold blend
  ring

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
