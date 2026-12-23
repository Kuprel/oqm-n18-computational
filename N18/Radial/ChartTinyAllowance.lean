import N18.Radial.ChartTinyAngle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole Real

def allowance (u : ℚ) : ℚ :=
  if u ≤ 1/10 then 3/100000
  else if u ≤ 2/5 then 2/10000
  else if u ≤ 4/5 then 1/1000
  else if u ≤ 99/100 then 1/50
  else 1/2

theorem allowance_nn (u : ℚ) : 0 ≤ (allowance u:ℝ) := by
  unfold allowance
  split_ifs <;> norm_num

theorem wave_bound {T : Tilt} (h : Near T) (R : Frame) (i : Axis) {u : ℚ}
    (hz : Hats.height R ≤ u) (hf : (rect T.rot R).1 ≤ u) :
    shape i.2.2 (Phase.x R^2) ≤ wave i (rect T.rot R).2 + (allowance u:ℝ) := by
  have hr : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact cos_bound _
  have g {q : ℚ} (he : u ≤ q) (hq : (q:ℝ) < 1) :
      shape i.2.2 (Phase.x R^2) ≤ wave i (rect T.rot R).2 + (3/12500)*(q:ℝ)/(1-q^2) := by
    have hu : (u:ℝ) ≤ q := by exact_mod_cast he
    rw [wave_eq]
    exact (shape_lip _ hr (cos_bound _)).trans
      (add_le_add le_rfl (x_change h R (hz.trans hu) (hf.trans hu) hq))
  unfold allowance
  split_ifs
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by norm_num))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by norm_num))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by norm_num))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by norm_num))
  norm_num
  exact (shape_le _ hr).trans (le_add_of_nonneg_left (wave_nn _ _))

def scale (u : ℚ) := (1+8*allowance u) * (100000000/99999999)

theorem scale_pos (u : ℚ) : 0 < (scale u:ℝ) := by
  have h := allowance_nn u
  unfold scale; push_cast; positivity

theorem scale_ge {T : Tilt} (h : Near T) (B : Ring) (u : ℚ) :
    (strip T B).weight * (1+8*(allowance u:ℝ)) ≤ scale u := by
  have e : (strip T B).weight ≤ 100000000/99999999 := by
    change (1-0)/T.k ≤ _
    rw [div_le_iff₀ T.k_pos]
    linarith only [h.almost]
  have hd := allowance_nn u
  rw [mul_comm,scale]; push_cast
  exact mul_le_mul_of_nonneg_left e (by positivity)

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
