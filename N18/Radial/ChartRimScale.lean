import N18.Radial.ChartRimAngles

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap

open Pole Real

def allowance (u : ℚ) : ℚ :=
  if u < 1 then max 0 ((71/100000)*u/(1-u^2)) else 1/2

theorem allowance_nn (u : ℚ) : 0 ≤ (allowance u:ℝ) := by
  unfold allowance
  split
  · exact_mod_cast le_max_left (0:ℚ) _
  norm_num

theorem wave_bound {T : Tilt} (h : Near T) (R : Frame) (i : Axis) {u : ℚ}
    (hz : Hats.height R ≤ u) (hf : (rect T.rot R).1 ≤ u) :
    shape i.2.2 (Phase.x R^2) ≤ wave i (rect T.rot R).2 + (allowance u:ℝ) := by
  have hr : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact cos_bound _
  have g {q : ℚ} (he : u ≤ q) (hq : (q:ℝ) < 1) :
      shape i.2.2 (Phase.x R^2) ≤ wave i (rect T.rot R).2 + (71/100000)*(q:ℝ)/(1-q^2) := by
    have hu : (u:ℝ) ≤ q := by exact_mod_cast he
    rw [wave_eq]
    exact (shape_lip _ hr (cos_bound _)).trans
      (add_le_add le_rfl (x_change h R (hz.trans hu) (hf.trans hu) hq))
  unfold allowance
  split
  · rename_i e
    refine (g (le_refl u) (by exact_mod_cast e)).trans (add_le_add le_rfl ?_)
    push_cast
    exact le_max_right _ _
  norm_num
  exact (shape_le _ hr).trans (le_add_of_nonneg_left (wave_nn _ _))

def scale (u : ℚ) := (1+8*allowance u) * (100000000/99999999)

theorem scale_pos (u : ℚ) : 0 < (scale u:ℝ) := by
  have h := allowance_nn u
  unfold scale; push_cast; positivity


end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
