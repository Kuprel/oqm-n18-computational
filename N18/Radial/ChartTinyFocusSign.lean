import N18.Radial.ChartTinyFocusSet

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

namespace Leg

variable (L : Leg)

theorem choice_sign {T : Tilt} {R : Frame} (he : T.e R = sign L.e) :
    T.eps R L.choice = sign L.ring.pos * (sign L.ring.b * L.ring.C.polarity) := by
  rw [Tilt.eps,he,← Circle.direction_eq,choice]
  cases L.e <;> cases L.ring.pos <;> cases L.ring.C.direction L.ring.b <;> norm_num [sign]

theorem direction {T : Tilt} {R : Frame} (he : T.e R = sign L.e) :
    T.starDir L.ring.C R L.ring.b L.choice = sign L.ring.pos := by
  rw [Tilt.starDir,L.choice_sign he,mul_left_comm,← sq,mul_pow,sign_sq,Circle.polarity_sq]
  ring

theorem branch {T : Tilt} {R : Frame} (he : T.e R = sign L.e) :
    T.branch L.ring.C R L.ring.b L.choice = L.ring.y T R := by
  rw [Tilt.branch,Ring.y]
  exact congrArg (· * (T.xi R - L.ring.C.root)) (L.direction he)

theorem root_cases {B : Ring} (h : B ∈ Ring.all) :
    (B.C.root = 0 ∧ B.pos = true) ∨ (1/4:ℝ) ≤ B.C.root- B.span ∨
      ((1/4:ℝ) ≤ B.C.root ∧ B.pos = true) := by
  simp only [Ring.all,Ring.parts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl) <;>
    norm_num [Circle.root,Ring.span]

theorem positive {T : Tilt} {x : Table} (hL : L ∈ all) (hx : x ∈ L.live T) :
    0 < T.star x.1.1 L.choice := by
  rcases root_cases ((L.mem_iff).mp hL).1 with ⟨hc,hp⟩|h|⟨h,hp⟩
  · refine T.star_pos_of_lead L.ring.C x.1.1 L.ring.b L.choice hc ?_ ?_
    · rw [L.direction hx.2.2.1,hp]; rfl
    rw [L.branch hx.2.2.1]; exact hx.2.2.2
  · apply T.star_pos_of_xi
    have e := (L.ring.radius T x.1.1 hx.2.1.1).trans_le hx.2.1.2
    rw [Tilt.radius] at e
    linarith only [(abs_le.mp e).1,T.bias.2,h]
  apply T.star_pos_of_xi
  have e := hx.2.1.1
  rw [Ring.y,hp] at e
  norm_num [sign] at e
  linarith only [T.bias.2,h,e]

end Leg

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
