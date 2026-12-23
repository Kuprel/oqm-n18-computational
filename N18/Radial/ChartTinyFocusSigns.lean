import N18.Radial.ChartTinyFocusPane

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

namespace Bound
variable {s b : Bool} {P : Vane.Pane} {R : Frame}

theorem shape_ok (h : Bound P s b R) (j : Fin 3) :
    Cap.shape j (Phase.x R^2) ≤ (Shifted.shape P.e.weights j:ℝ) := by
  have hz : Phase.x R^2 ∈ Icc (0:ℝ) 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  have hc := h.e.1
  fin_cases j <;> norm_num [Cap.shape,Shifted.shape]
  · gcongr
    · exact sub_nonneg.mpr hz.2
    exact hc.1
  · refine ⟨?_,mul_le_mul hc.2 (sub_le_sub_left hc.1 _)
      (sub_nonneg.mpr hz.2) (hz.1.trans hc.2)⟩
    nlinarith only [sq_nonneg (Phase.x R^2-1/2)]
  gcongr
  exact hc.2

theorem side_ok (h : Bound P s b R) (e : Bool) :
    1 + sign e * Phase.x R ≤ (Shifted.side P.y e:ℝ) := by
  cases e
  · norm_num [Shifted.side,sign]
    have g := h.x.1
    rw [Fast.Word.a_ok] at g
    linarith only [g]
  simpa [Shifted.side,sign] using h.x.2

theorem side_nn (R : Frame) (e : Bool) : 0 ≤ 1 + sign e * Phase.x R := by
  have hx : |Phase.x R| ≤ 1 := by rw [← longitude_eq]; exact Real.abs_cos_le_one _
  cases e <;> norm_num [sign] <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem mark_eq (hR : Interior R) (i : Axis) :
    mark i (tag s b R) = Bank.hat i.1 s b (Hats.height R) *
      (1+sign i.2.1 * Phase.x R) * Cap.shape i.2.2 (Phase.x R^2) := by
  have e : mark i (tag s b R) =
      Bank.hat i.1 s b (Hats.height R)*Mesh.factor i.2 (Mesh.longitude R) := by
    rw [← hR.regular]
    simp only [mark,feature,columnValue,tag,Bank.hat,Node.component,Node.weight,
      Key.node,Hats.height,ite_mul,zero_mul]
  rw [e]
  rcases i with ⟨k,u,j⟩
  cases u <;> fin_cases j <;> norm_num [Mesh.factor,longitude_eq,Cap.shape,sign] <;> ring

theorem mark_le (h : Bound P s b R) (hR : Interior R) (i : Axis) :
    mark i (tag s b R) ≤ (Shifted.height P i:ℝ) := by
  rw [mark_eq hR,Shifted.height,Rat.cast_max,Rat.cast_mul,Rat.cast_mul]
  have hh := (Arch.hat_nn s b R i.1).trans (h.hat _)
  have ht := (side_nn R i.2.1).trans (h.side_ok _)
  exact le_max_of_le_right (mul_le_mul
    (mul_le_mul (h.hat _) (h.side_ok _) (side_nn ..) hh)
    (h.shape_ok _) (Arch.Directed.shape_nn ..) (mul_nonneg hh ht))

end Bound

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
