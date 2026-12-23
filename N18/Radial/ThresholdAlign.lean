import N18.Radial.ThresholdAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def lateral (u : Direction) (R : Frame) := u.x * east R - u.y * north R

structure Align (u v : Direction) (L : Frame) : Prop where
  axial : Axial L
  same : v.z = u.z
  line : ∀ R, lateral v (L*R) = lateral u R

def flipAxis (u : Direction) : Direction :=
  ⟨u.x,-u.y,u.z,by simpa using u.unit⟩

theorem lateral_proj (u : Direction) (R : Frame) :
    lin (flipAxis u) (sample R) = lateral u R + u.z*zed R := by
  rw [← proj]
  unfold dot flipAxis lateral axis
  dsimp
  ring

theorem aim (u v : Direction) (he : v.z = u.z) : ∃ L : Frame, Align u v L := by
  let x := vec (flipAxis u)
  let y := vec (flipAxis v)
  let L := (ℝ ∙ (x-y))ᗮ.reflection
  have hx : L x = y :=
    Submodule.reflection_sub ((vec_norm _).trans (vec_norm _).symm)
  have hl : Axial L := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_left]
    simp [x,y,vec_inner,flipAxis,pole,dot,he]
  refine ⟨L,hl,he,fun R => ?_⟩
  have hxy : lin (flipAxis v) (sample (L*R)) = lin (flipAxis u) (sample R) := by
    change ⟪y,L (sample R)⟫_ℝ = ⟪x,sample R⟫_ℝ
    rw [← hx,L.inner_map_map]
  rw [lateral_proj,lateral_proj,hl.fixed,he] at hxy
  exact add_right_cancel hxy

namespace Align
variable {u v : Direction} {L : Frame} (a : Align u v L)
variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1) (b : Bool)
include a

theorem weight (q : ℝ) : prior q v b = prior q u b := by
  rw [prior,prior,den,den,a.same]

theorem vertical : (conditional h h' v b).z = (conditional h h' u b).z := by
  unfold conditional
  split
  · simp only [steer,den,a.same]
  · exact congrArg (sign b * ·) a.same

theorem raw (R : Frame) :
    dot (conditional h h' v b) (axis (L*R)) = dot (conditional h h' u b) (axis R) := by
  have he := a.line R
  unfold lateral at he
  unfold conditional
  split
  · simp only [dot,steer,axis,den,a.axial.fixed,a.same]
    linear_combination (sign b * scale p / (1 + sign b * bias p * u.z)) * he
  · simp only [dot,axis,a.same,a.axial.fixed]
    linear_combination sign b * he

theorem folded (R : Frame) :
    dot (conditional h h' v b) (capAxis (L*R)) =
      dot (conditional h h' u b) (capAxis R) := by
  unfold capAxis
  rw [a.axial.fixed]
  split
  · exact a.raw h h' b R
  · rw [dot_neg,dot_neg,a.raw h h']

theorem density {P : Direction → Profile} (hp : P v = P u) (x : Frame × Bool) :
    (preparation P).density v (conditional h h' v b) (L*x.1,x.2) =
    (preparation P).density u (conditional h h' u b) x := by
  change fields capAxis (fun t => (P t).shape) v (conditional h h' v b) (L*x.1,x.2) =
    fields capAxis (fun t => (P t).shape) u (conditional h h' u b) x
  simp only [fields,hp,Shape.first,Shape.second,a.folded h h',a.vertical h h',cap_height,
    a.axial.fixed]

end Align
end Threshold

end
end N18.Interpolation.LabelLaw.Ball
