import N18.Radial.ChartRimBranch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers 


namespace Cell
variable (J : Cell) (B : Ring)

def favorable := flag B = true ∧ (1/2500 ≤ J.base B ∨ (B.pos = true ∧ B.C.root = 0))

instance : Decidable (J.favorable B) := by unfold favorable; infer_instance

theorem favorable_rate {T : Tilt} (h : Near T) {R : Frame}
    (g : J.active B T R) (hf : J.favorable B) :
    T.t * B.y T R - 352/1000000 ≤ T.drift B.C R B.b := by
  obtain ⟨a,p⟩ := hf
  have e : sign B.b * B.C.polarity = sign B.pos := by
    have k := flag_eq B
    rw [a] at k
    change 1 = _ at k
    linear_combination -sign B.pos * k - (sign B.b * B.C.polarity) * sign_sq B.pos
  unfold Tilt.drift Ring.y
  rw [e]
  rcases p with b|⟨b,c⟩
  · have v := h.drift R
    have q := J.plus B h g b
    rw [q] at v ⊢
    cases z : B.pos <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;>
      linarith only [(abs_le.mp v).1,(abs_le.mp v).2]
  · rw [b,c,Rat.cast_zero,mul_zero,sub_zero,sub_zero]
    change T.t * (1 * T.xi R) - _ ≤ 1 * Hats.height R
    linarith only [(abs_le.mp (h.height R)).1,
      mul_le_of_le_one_left (T.xi_range R).1 T.tilt.2]

theorem better {Q : Scenario} {G : Guide} (h : G.Valid Q) {R : Frame}
    (g : J.active B Q.T R) (hf : J.favorable B)
    (ho : (B.C.straight,B.b) ≠ (true,true)) (hy : 0 ≤ (strip Q.T B).y R) :
    10697/10000 * (strip Q.T B).y R ≤ B.y Q.T R + Q.T.offset B.C R B.b := by
  rw [strip_eq,shift,if_neg ho] at hy ⊢
  have hc := Q.T.bias.1
  have hn : 0 ≤ B.y Q.T R := by linarith only [hy,hc]
  rw [Tilt.offset_eq]
  linarith only [mul_le_mul_of_nonneg_right h.2.2.2.2 hn,
    mul_le_mul_of_nonneg_left (J.favorable_rate B h.1 g hf) hc,hc]

end Cell

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
