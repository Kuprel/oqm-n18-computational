import N18.Radial.ThresholdCriterion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

/-- An isometry fixing the Schmidt axis. -/
def Axial (L : Frame) : Prop := L (vec pole) = vec pole

def liftFrame (L : Frame) (x : Table) : Table := ((L*x.1.1,x.1.2),x.2)

theorem lift_meas (L : Frame) : Measurable (liftFrame L) := by
  unfold liftFrame
  fun_prop

theorem lift_push (L : Frame) (s t : Bool) :
    (uniform.map (tag s t)).map (liftFrame L) = uniform.map (tag s t) := by
  have hm := measurePreserving_mul_left uniform L
  rw [Measure.map_map (lift_meas L) (tag_meas s t)]
  change uniform.map (tag s t ∘ fun R => L * R) = _
  rw [← Measure.map_map (tag_meas s t) hm.measurable,hm.map_eq]

theorem lift_law (L : Frame) : MeasurePreserving (liftFrame L) tableLaw tableLaw := by
  refine ⟨lift_meas L,?_⟩
  rw [table_eq]
  simp only [Measure.map_add _ _ (lift_meas L),lift_push]

theorem axis_inner (R S : Frame) :
    dot (axis R) (axis S) = ⟪sample R,sample S⟫_ℝ := by
  simp [dot,axis,east,north,zed,first,second,pole,lin,vec,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

namespace Axial
variable {L : Frame} (h : Axial L)
include h

theorem fixed (R : Frame) : zed (L*R) = zed R := by
  change ⟪vec pole,L (sample R)⟫_ℝ = ⟪vec pole,sample R⟫_ℝ
  rw [← h, L.inner_map_map,h]

theorem plane (R S : Frame) :
    east (L*R) * east (L*S) + north (L*R) * north (L*S) =
      east R * east S + north R * north S := by
  have he : dot (axis (L*R)) (axis (L*S)) = dot (axis R) (axis S) := by
    rw [axis_inner,axis_inner]
    exact L.inner_map_map _ _
  simp only [dot,axis,h.fixed] at he
  exact add_right_cancel he

theorem cosine (R S : Frame) :
    Phase.cosine (L*R) (L*S) = Phase.cosine R S := by
  simp only [Phase.cosine,Phase.x,Phase.y,h.fixed]
  linear_combination Phase.slope (zed R) * Phase.slope (zed S) * h.plane R S

theorem size (R : Frame) :
    Phase.x (L*R)^2 + Phase.y (L*R)^2 = Phase.x R^2 + Phase.y R^2 := by
  simpa only [Phase.cosine,← sq] using h.cosine R R

theorem sine_sq (R S : Frame) :
    Phase.sine (L*R) (L*S)^2 = Phase.sine R S^2 := by
  have ht (A B : Frame) : Phase.cosine A B^2 + Phase.sine A B^2 =
      (Phase.x A^2 + Phase.y A^2) * (Phase.x B^2 + Phase.y B^2) := by
    unfold Phase.cosine Phase.sine
    ring
  have he := ht (L*R) (L*S)
  rw [h.size,h.size,← ht R S,h.cosine] at he
  exact add_left_cancel he

theorem angular (k : Bool) (A B C : ℝ) (R S : Frame) :
    Phase.angular k A B C (L*R) (L*S) = Phase.angular k A B C R S := by
  simp only [Phase.angular,Phase.pattern,Phase.four,Phase.twice,h.cosine,mul_pow,h.sine_sq]

end Axial
end Threshold

end
end N18.Interpolation.LabelLaw.Ball
