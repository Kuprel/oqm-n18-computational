import N18.Radial.ChartCurvatureSupport

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Mesh Real
variable (a tilt : Bool) (d : ℝ) {c y : ℝ}

def pointing (hc : |c| < 1) (y : ℝ) : Direction :=
  ⟨sign a*W a c y,0,H a c y,by
    rw [mul_pow,sign_sq]
    have m : H a c y ^ 2 + W a c y ^ 2 = 1 := track_unit a true 1 hc y
    linarith only [m]⟩

def act (S : Profile) (s : Bool) (w v : Direction) :=
  if s then S.shape.first w v else S.shape.second w v

theorem act_fold (S : Profile) (s : Bool) (w : Direction) (R : Frame) :
    act S s w (capAxis R) = fold R * act S s w (axis R) := by
  unfold fold capAxis act
  by_cases h : 0 ≤ zed R <;> cases s <;> simp [h,S.odd.first,S.odd.second]

theorem act_ofData {B : Ball.Data} {S : Profile} (h : Box.Matches B S)
    (s : Bool) (w v : Direction) :
    act S s w v = (Box.Three.ofData B s).eval (dot w v) v.z w.z := by
  obtain ⟨hs,eq⟩ := h
  cases s <;> simp only [act,eq,N18.Interpolation.LabelLaw.Shape.first,
    N18.Interpolation.LabelLaw.Shape.second,Ball.Data.model,Box.Three.ofData,
    Bool.false_eq_true,if_false,if_true,Box.Three.eval,val_scale,val_sub,
    Power.val,Rat.cast_zero,Rat.cast_neg,Rat.cast_one] <;> ring

theorem look (hc : |c| < 1) (hy : 0 ≤ cos y) {R : Frame} (hR : Interior R) :
    dot (pointing a hc y) (capAxis R) = coord c (sin y) a (latitude R) (longitude R) := by
  rw [dot,cap_x hR,cap_height,coord,latitude_eq,Hats.height,transverse,← cos_sq',sqrt_sq hy]
  simp only [pointing,H,W,den,rho,Chart.axial]
  ring

theorem channel_full {B : Ball.Data} {S : Profile} (h : Box.Matches B S)
    (hc : |c| < 1) (hy : 0 ≤ cos y) {R : Frame} (hR : Interior R) (s : Bool) :
    channel S.shape s c (sin y) a (latitude R) (longitude R) =
      fold R * (Box.Three.ofData B s).eval ((track a tilt d c y).X R) (zed R) (H a c y) := by
  have q : dot (pointing a hc y) (axis R) = (track a tilt d c y).X R := by
    simp [pointing,axis,dot,State.X,track,add_comm]
  rw [← q]
  change _ = fold R * (Box.Three.ofData B s).eval _ (axis R).z (pointing a hc y).z
  rw [← act_ofData h,← act_fold,act_ofData h,look a hc hy hR,cap_height]
  obtain ⟨hs,eq⟩ := h
  rw [eq,Box.Three.channel_eq B hs,latitude_eq]
  rfl

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
