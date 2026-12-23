import N18.Radial.ChartTinyWave

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole Real

def shape (j : Fin 3) (u : ℝ) := ![(1-u)^2/2,u*(1-u),u^2/2] j

theorem wave_eq (i : Axis) (y : ℝ) : wave i y = shape i.2.2 (cos (π*y)^2) := by
  rcases i with ⟨k,b,j⟩
  fin_cases j <;> cases b <;> simp [wave,swap,Mesh.factor,shape] <;> ring

theorem shape_le (j : Fin 3) {u : ℝ} (h : u ∈ Icc 0 1) : shape j u ≤ 1/2 := by
  fin_cases j <;> simp [shape] <;> nlinarith [h.1,h.2]

theorem shape_lip (j : Fin 3) {u v : ℝ} (h : u ∈ Icc 0 1) (k : v ∈ Icc 0 1) :
    shape j u ≤ shape j v + |u-v| := by
  have h₁ : |(u+v)/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [h.1,h.2,k.1,k.2])
  have h₂ : |(u+v)/2-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [h.1,h.2,k.1,k.2])
  have h₃ : |1-u-v| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [h.1,h.2,k.1,k.2])
  have g {w : ℝ} (hw : |w| ≤ 1) : (u-v)*w ≤ |u-v| :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw
  fin_cases j <;> simp [shape] <;> linarith only [g h₁,g h₂,g h₃]

theorem cos_bound (a : ℝ) : cos a^2 ∈ Icc 0 1 :=
  ⟨sq_nonneg _,by nlinarith only [sin_sq_add_cos_sq a,sq_nonneg (sin a)]⟩

theorem wave_le (i : Axis) (y : ℝ) : wave i y ≤ 1/2 := by
  rw [wave_eq]
  exact shape_le _ (cos_bound _)

theorem mid_eq (i : Axis) (s b : Bool) {R : Frame} (hR : Interior R) :
    mid i (tag s b R) = Bank.hat i.1 s b (Hats.height R) * shape i.2.2 (Phase.x R ^ 2) := by
  have eq (j : Axis) : mark j (tag s b R) =
      Bank.hat j.1 s b (Hats.height R)*Mesh.factor j.2 (longitude R) := by
    rw [← hR.regular]
    simp only [mark,feature,columnValue,tag,Bank.hat,Node.component,Node.weight,
      Key.node,Hats.height,ite_mul,zero_mul]
  have hw := wave_eq i (longitude R/π)
  rw [wave,mul_div_cancel₀ _ pi_pos.ne',longitude_eq] at hw
  rw [mid,eq,eq,show (swap i).1 = i.1 by rfl,← mul_add,mul_div_assoc,hw]

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
