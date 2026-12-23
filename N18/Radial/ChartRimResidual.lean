import N18.Radial.ChartRimPrimary
import N18.Radial.ChartRimBetter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers 


namespace Cell
variable (J : Cell) (B : Ring)

def floorRate (G : Guide) (a : ℚ) :=
  if (B.C.straight,B.b) = (true,true) then northFee J.l a
  else a * if J.favorable B then 10697/10000 else G.discount

theorem residual {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    {R : Frame} (hR : Interior R) (g : J.active B Q.T R) (hy : 0 ≤ (strip Q.T B).y R) :
    (J.floorRate B G (J.score B G Q.P.data) : ℝ) * (strip Q.T B).y R ≤
      Q.residual debitRate (tag B.C.straight B.b R) := by
  have hn : 0 ≤ (J.score B G Q.P.data:ℝ) := by
    rw [score,amount,Rat.cast_max,Rat.cast_zero]
    exact le_max_left _ _
  have hraw := J.raw B h hR g hy
  unfold floorRate
  split
  next ho =>
    obtain ⟨a,b⟩ := Prod.mk.inj ho
    have c : B.C = .axis := by
      cases m : B.C <;> simp [m,Circle.straight] at a ⊢
    have hx : B.y Q.T R = Q.T.xi R := by
      rw [← B.radius Q.T R (by rw [strip_eq] at hy; exact (shift_nn _ _).trans (sub_nonneg.mp hy)),
        c,Q.T.north_radius]
    have hy' : (strip Q.T B).y R = Q.T.xi R := by rw [strip_eq,hx,shift,if_pos ho,sub_zero]
    have hl := g.1
    rw [hy'] at hl
    rw [hy',a,b]
    rw [hx,a,b,c,Q.T.north_offset] at hraw
    have hc := h.2.2.2.2.trans (mul_le_of_le_one_right Q.T.bias.1 Q.T.tilt.2)
    exact northFee_ok hl (Q.T.xi_range R).1 (h.1.height R) (abs_nonneg _) hc
      (debit_north R) hraw (hs hR)
  next ho =>
    have hx : ¬ primary (tag B.C.straight B.b R) := ho
    rw [Scenario.residual,debit,bill_partner debit_other hx,mul_zero,sub_zero,
      Rat.cast_mul,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ hn).trans hraw
    split
    next hf =>
      push_cast
      exact J.better B h g hf ho hy
    exact lead B h hy

end Cell

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
