import N18.Radial.ChartTinyArchToll

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {R : Frame}

theorem bounded_ramp {u v : ℝ} (h : u ≤ max 0 v) (y : ℝ) :
    u*max 0 y ≤ max 0 (y*v) := by
  rcases le_total y 0 with h₁|h₁
  · rw [max_eq_left h₁,mul_zero]; exact le_max_left _ _
  rw [max_eq_right h₁,mul_comm]
  exact (mul_le_mul_of_nonneg_left h h₁).trans (by rw [mul_max_of_nonneg _ _ h₁,mul_zero])

theorem full_price (h : Setup g Q.T) (k : Prepared r Q) (hR : Interior R)
    (hv : (view g B l u).Holds Q.T R) (hy : 0 ≤ B.ring.y Q.T R) :
    ramps (lead r g (directions B) l u) (follow r g (directions B) l u)
      (Q.T.offset B.ring.C R B.ring.b) (B.ring.y Q.T R) ≤
      Q.f (tag B.ring.C.straight B.ring.b R) := by
  obtain ⟨a,ha,hb⟩ := Wing.Cell.choice B.ring Q.T R
  rw [← flag_eq] at ha
  have he : Q.T.eps R (!a) = sign (!(directions B).flag) := by
    rw [Tilt.eps] at ha ⊢
    cases a <;> cases h' : (directions B).flag <;> rw [h'] at ha <;>
      simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false] at ha ⊢ <;>
      linarith only [ha]
  have hr := hb.trans (B.ring.radius _ _ hy).symm
  rw [Q.price hR,Q.T.split_branch _ _ _ hr hR Q.P Q.nz,B.ring.radius _ _ hy]
  exact add_le_add (bounded_ramp (toll_ok h k hR hv ha) _) (bounded_ramp (toll_ok h k hR hv he) _)

theorem toll_nn (r : TinyNative.Delta.Rates) (g : Base) (b : BandData) (l u : ℚ) (e : Bool) :
    0 ≤ toll r g b l u e := by
  unfold toll
  exact le_max_left _ _

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
