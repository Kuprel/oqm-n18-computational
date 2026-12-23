import N18.Radial.ChartTinyFocusRectangle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open Real Fixed Fixed.Interval Arch TinyNative.Delta

theorem projection_identity (D : Curvature.Rotation) (R : Frame) (hz : Hats.height R < 1) :
    (1-Hats.height R^2) * (Phase.x R^2 - cos (π*(rect D R).2)^2) =
      ((rect D R).1^2 - Hats.height R^2) * (1 - cos (π*(rect D R).2)^2) := by
  let f := (rect D R).1
  let y := (rect D R).2
  have hf : f ∈ Icc 0 1 := (rect_range D R).1
  have ha : xCoord D f y ^ 2 + zCoord D f y ^ 2 =
      f^2+(1-f^2)*cos (π*y)^2 := by
    rw [xCoord,mul_pow,D.unit,one_mul,zCoord]
    have eq := congrArg (· * (f^2+(side f y)^2)) D.norm
    have hb : (side f y)^2 = (1-f^2)*cos (π*y)^2 := by
      rw [side,mul_pow,sq_sqrt (by nlinarith only [hf.1,hf.2])]
    linarith only [eq,hb]
  have hq : Hats.height R^2 = zCoord D f y^2 := by
    rw [rect_height D R,mul_pow,fold_sq,one_mul]
  have h0 : 0 ≤ Hats.height R := abs_nonneg _
  have hp : 0 < 1-Hats.height R^2 := by nlinarith only [hz,h0]
  have gx : (1-Hats.height R^2) * Phase.x R^2 = xCoord D f y^2 := by
    rw [rect_cos D R,div_pow,mul_pow,fold_sq,one_mul,
      ← hq,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  rw [mul_sub,gx,hq]
  change xCoord D f y ^ 2 - (1-zCoord D f y ^ 2)*cos (π*y)^2 =
    (f^2-zCoord D f y ^ 2)*(1-cos (π*y)^2)
  linarith only [ha]

theorem relative (D : Curvature.Rotation) {R : Frame} (hR : Interior R) :
    ((1-(rect D R).1^2) * (1-Hats.height R^2)⁻¹) *
      sine2 (rect D R).2 = 1-Phase.x R^2 := by
  have hd : 0 < 1-Hats.height R^2 := by
    nlinarith only [hR.height.1,hR.height.2]
  rw [sine2,Real.sin_sq,mul_right_comm,← div_eq_mul_inv,div_eq_iff hd.ne']
  linarith only [projection_identity D R hR.height.2]

theorem angular_shift {f z : Fast.Word} {D : Curvature.Rotation} {R : Frame} (hR : Interior R)
    (hf : f.interval.Holds (rect D R).1)
    (hz : z.interval.Holds (Hats.height R)) (j : Fin 3) :
    Cap.shape j (Phase.x R^2) ≤ periodic (ratios f z) j (rect D R).2 := by
  have hx : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  apply periodic_le _ hx
  let a := Fast.Word.one.sub (f.prod f)
  let b := Fast.Word.one.sub (z.prod z)
  let r := a.prod b.positive
  let y := (rect D R).2
  intro h
  have hb : 0 < b.interval.a := of_decide_eq_true h
  have ha : a.interval.Holds (1-(rect D R).1^2) := by
    simp only [a,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,sq]
    exact one_ok.sub (hf.mul hf)
  have hc : b.interval.Holds (1-Hats.height R^2) := by
    simp only [b,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,sq]
    exact one_ok.sub (hz.mul hz)
  have g := ha.mul (holds_positive hc hb)
  have h₀ : 0 ≤ sine2 y := sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right g.1 h₀
  have h₂ := mul_le_mul_of_nonneg_right g.2 h₀
  dsimp only [y] at h₁ h₂
  rw [relative D hR] at h₁ h₂
  change real (min Fast.Word.unit (max 0 r.a)) * _ ≤ _ ∧ _ ≤ real (max 0 r.b) * _
  simp only [r,Fast.Word.a_ok,Fast.Word.b_ok,Fast.Word.prod_ok,Fast.Word.positive_ok,real_min,real_max,real_zero]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) h₀) ?_,
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) h₀)⟩
  rw [max_mul_of_nonneg _ _ h₀,zero_mul]
  exact max_le (sub_nonneg.mpr hx.2) h₁

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
