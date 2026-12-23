import N18.Radial.ChartTinyGuide

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

def strong (Q : Scenario) := ∀ {R : Frame}, Interior R →
  1/3 * (Q.T.xi R + Q.T.c * Hats.height R) ≤ Q.f (northTag R)

namespace Cell
variable (B : Ring)

theorem choice (T : Tilt) (R : Frame) :
    ∃ a, T.eps R a = sign (flag B) ∧ T.branch B.C R B.b a = B.y T R := by
  have ex : ∃ a, T.eps R a = sign (flag B) := by
    rcases sq_eq_one_iff.mp (T.e_sq R) with e|e
    · exact ⟨flag B,by rw [Tilt.eps,e,mul_one]⟩
    exact ⟨!flag B,by rw [Tilt.eps,e]; cases flag B <;> simp [sign]⟩
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,ha,?_⟩
  rw [Tilt.branch,ha,flag_eq,Ring.y,← mul_assoc _ (sign B.b * B.C.polarity),
    ← sq,mul_pow,sign_sq,Circle.polarity_sq,one_mul,one_mul]

theorem lead {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {R : Frame} (hy : 0 ≤ (strip Q.T B).y R) :
    G.discount * (strip Q.T B).y R ≤ B.y Q.T R + Q.T.offset B.C R B.b := by
  have g := mul_le_mul_of_nonneg_right h.2.2.1 hy
  refine g.trans ?_
  rw [strip_eq] at hy ⊢
  have hy' := (shift_nn Q.T B).trans (sub_nonneg.mp hy)
  by_cases he : (B.C.straight,B.b) = (true,true)
  · obtain ⟨a,b⟩ := Prod.mk.inj he
    have c : B.C = .axis := by cases e : B.C <;> simp_all [Circle.straight]
    have hc := mul_nonneg Q.T.bias.1 (show 0 ≤ Hats.height R from abs_nonneg _)
    rw [shift,if_pos he,sub_zero,c,b,Q.T.north_offset]
    linarith only [hc,mul_nonneg Q.T.bias.1 hy']
  have u := h.1.offset R B.C B.b
  rw [B.radius Q.T R hy'] at u
  rw [shift,if_neg he]
  linarith only [u,Q.T.bias.1,mul_le_mul_of_nonneg_left Q.T.bias.2 Q.T.bias.1]

variable (J : Cell)
def score (B : Ring) (G : Guide) (D : Ball.Data) :=
  J.amount B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C D)

theorem raw {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {R : Frame} (hR : Interior R) (g : J.active B Q.T R) (hy : 0 ≤ (strip Q.T B).y R) :
    J.score B G Q.P.data * (B.y Q.T R + Q.T.offset B.C R B.b) ≤
      Q.f (tag B.C.straight B.b R) := by
  obtain ⟨a,ha,hb⟩ := choice B Q.T R
  have hr : Q.T.branch B.C R B.b a = Q.T.radius B.C R := by
    rw [hb,B.radius Q.T R (by rw [strip_eq] at hy; exact (shift_nn _ _).trans (sub_nonneg.mp hy))]
  have hcost := (J.span_ok B h hR g ha).1
  have hz : 0 ≤ B.y Q.T R + Q.T.offset B.C R B.b :=
    (mul_nonneg h.2.1 hy).trans (lead B h hy)
  rw [Q.price hR,Q.T.split_branch _ _ _ hr hR Q.P Q.nz,← hr,hb,score,amount,
    Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl hcost) hz) ?_
  rw [mul_max_of_nonneg _ _ hz,mul_zero]
  exact le_add_of_nonneg_right (le_max_left _ _)

end Cell

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
