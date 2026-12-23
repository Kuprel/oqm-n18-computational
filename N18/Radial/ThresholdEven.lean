import N18.Radial.ThresholdAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def mirror : Frame := (ℝ ∙ vec second)ᗮ.reflection

theorem twice_mirror (R : Frame) : mirror*(mirror*R) = R := by
  ext1 x
  exact Submodule.reflection_reflection (ℝ ∙ vec second)ᗮ (R x)

theorem mirror_table : Function.Involutive (liftFrame mirror) := by
  rintro ⟨⟨R,b⟩,s⟩
  simp only [liftFrame,twice_mirror]

theorem mirror_axial : Axial mirror := by
  apply Submodule.reflection_mem_subspace_eq_self
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [vec_inner]
  norm_num [pole,second,dot]

theorem mirror_coord (v : Direction) (R : Frame) :
    lin v (sample (mirror*R)) = lin v (sample R) - 2 * north R * dot v second := by
  change lin v ((ℝ ∙ vec second)ᗮ.reflection (sample R)) = _
  rw [Submodule.reflection_orthogonal_apply]
  have h (x : E) : lin v (-x) = -lin v x := inner_neg_right _ _
  rw [h,reflect_lin,north]
  ring

theorem mirror_east (R : Frame) : east (mirror*R) = east R := by
  rw [east,mirror_coord]
  norm_num [first,second,dot,east]

theorem mirror_north (R : Frame) : north (mirror*R) = -north R := by
  rw [north,mirror_coord,dot_self]
  unfold north
  ring

abbrev Even := Fin 9 → Fin 4 → ℝ

def full (w : Even) : Vector9 := fun i => ![w i 0,w i 1,0,w i 2,0,w i 3,0]
def keep (v : Vector9) : Even := fun i => ![v i 0,v i 1,v i 3,v i 5]

theorem push (i : Fin 9) (j : Fin 7) (v : Vector9) (R : Frame) :
    2 * (full (keep v) i j * entry (i,j) R) =
    v i j * entry (i,j) R + v i j * entry (i,j) (mirror*R) := by
  have hx : Phase.x (mirror*R) = Phase.x R := by
    simp only [Phase.x,mirror_axial.fixed,mirror_east]
  have hy : Phase.y (mirror*R) = -Phase.y R := by
    simp only [Phase.y,mirror_axial.fixed,mirror_north,mul_neg]
  have hx₂ : Phase.x2 (mirror*R) = Phase.x2 R := by simp only [Phase.x2,hx,hy,neg_sq]
  have hy₂ : Phase.y2 (mirror*R) = -Phase.y2 R := by simp only [Phase.y2,hx,hy,mul_neg]
  have hx₄ : Phase.x4 (mirror*R) = Phase.x4 R := by simp only [Phase.x4,hx₂,hy₂,neg_sq]
  have hy₄ : Phase.y4 (mirror*R) = -Phase.y4 R := by simp only [Phase.y4,hx₂,hy₂,mul_neg]
  fin_cases j <;> simp [full,keep,entry,Node.feature,Phase.wave,hx,hy,hx₂,hy₂,hx₄,hy₄,
    mirror_axial.fixed,two_mul]

theorem compress (v : Vector9) (R : Frame) :
    2*field (full (keep v)) R = field v R + field v (mirror*R) := by
  unfold field
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => push j.1 j.2 v R

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
