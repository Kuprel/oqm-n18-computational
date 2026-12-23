import N18.Radial.ChartTinyRidgeShift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole Real

open Cap (wave wave_eq cos_bound shape shape_le shape_lip x_identity wave_nn)

theorem x_change {T : Tilt} {r : ℚ} (h : Range T r) (R : Frame) {u : ℝ} (hz : Hats.height R ≤ u)
    (hf : (rect T.rot R).1 ≤ u) (hu : u < 1) :
    |Phase.x R^2 - cos (π*(rect T.rot R).2)^2| ≤ (21/10*(r:ℝ))*u/(1-u^2) := by
  let f := (rect T.rot R).1
  let z := Hats.height R
  have hz0 : 0 ≤ z := abs_nonneg _
  have hu0 : 0 ≤ u := hz0.trans hz
  have hu1 : 0 < 1-u^2 := by nlinarith only [hu,hu0]
  have h₀ : 1-u^2 ≤ 1-Hats.height R^2 := sub_le_sub_left (pow_le_pow_left₀ hz0 hz _) _
  rw [le_div_iff₀ hu1,mul_comm]
  refine (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (hu1.le.trans h₀),← abs_mul,x_identity T R (hz.trans_lt hu),abs_mul]
  have hc := cos_bound (π*(rect T.rot R).2)
  rw [abs_of_nonneg (sub_nonneg.mpr hc.2)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hc.1)).trans ?_
  have he : |f-z| ≤ 21/20*(r:ℝ) := by
    refine (abs_sub_le f (T.xi R) z).trans ?_
    rw [abs_sub_comm _ z]
    change |(rect T.rot R).1-T.xi R| + |Hats.height R - T.xi R| ≤ _
    linarith only [h.norm R,h.height R,h.1.1]
  change |f^2-z^2| ≤ _
  rw [show f^2-z^2=(f-z)*(f+z) by ring,abs_mul]
  have ha : |f+z| ≤ 2*u := by
    rw [abs_of_nonneg (add_nonneg (rect_range _ _).1.1 hz0)]
    change f ≤ u at hf
    change z ≤ u at hz
    linarith only [hf,hz]
  linarith only [mul_le_mul he ha (abs_nonneg _) (mul_nonneg (by norm_num) h.1.1)]


def allowance (r u : ℚ) : ℚ :=
  if u ≤ 3/100 then 64/1000*r
  else if u ≤ 3/50 then 128/1000*r
  else if u ≤ 1/10 then 22/100*r
  else if u ≤ 1/5 then 44/100*r
  else if u ≤ 1/2 then 14/10*r
  else if u ≤ 4/5 then 47/10*r
  else if u ≤ 19/20 then 21*r
  else 1/2

theorem allowance_nn {r : ℚ} (hr : 0 ≤ (r:ℝ)) (u : ℚ) : 0 ≤ (allowance r u:ℝ) := by
  unfold allowance
  split_ifs <;> push_cast <;> positivity

theorem wave_bound {T : Tilt} {r : ℚ} (h : Range T r) (R : Frame) (i : Axis) {u : ℚ}
    (hz : Hats.height R ≤ u) (hf : (rect T.rot R).1 ≤ u) :
    shape i.2.2 (Phase.x R^2) ≤ wave i (rect T.rot R).2 + (allowance r u:ℝ) := by
  have hr : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact cos_bound _
  have g {q : ℚ} (he : u ≤ q) (hq : (q:ℝ) < 1) :
      shape i.2.2 (Phase.x R^2) ≤ wave i (rect T.rot R).2 + (21/10*(r:ℝ))*(q:ℝ)/(1-q^2) := by
    have hu : (u:ℝ) ≤ q := by exact_mod_cast he
    rw [wave_eq]
    exact (shape_lip _ hr (cos_bound _)).trans
      (add_le_add le_rfl (x_change h R (hz.trans hu) (hf.trans hu) hq))
  unfold allowance
  split_ifs
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  · next e => exact (g e (by norm_num)).trans (add_le_add le_rfl (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith only [h.1.1]))
  norm_num
  exact (shape_le _ hr).trans (le_add_of_nonneg_left (wave_nn _ _))

def scale (r u : ℚ) := (1+8*allowance r u) * (1000000/999999)

theorem scale_pos {r : ℚ} (hr : 0 ≤ (r:ℝ)) (u : ℚ) : 0 < (scale r u:ℝ) := by
  have h := allowance_nn hr u
  unfold scale; push_cast; positivity

theorem scale_ge {T : Tilt} {r : ℚ} (h : Range T r) (B : Ring) (u : ℚ) :
    (strip r T B).weight * (1+8*(allowance r u:ℝ)) ≤ scale r u := by
  have e : (strip r T B).weight ≤ 1000000/999999 := by
    change (1-0)/T.k ≤ _
    rw [div_le_iff₀ T.k_pos]
    linarith only [h.high]
  have hd := allowance_nn (r := r) h.1.1 u
  rw [mul_comm,scale]; push_cast
  exact mul_le_mul_of_nonneg_left e (by positivity)



end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
