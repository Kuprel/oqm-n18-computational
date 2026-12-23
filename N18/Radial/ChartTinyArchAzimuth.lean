import N18.Radial.ChartTinyArchView

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval

theorem sight {g : Base} {T : Tilt} (h : Setup g T)
    {B : Panel} (hb : B.good) {l u : ℚ} {x : Table}
    (hx : x ∈ B.sector.area T l u) : (view g B l u).Holds T x.1.1 :=
  B.holds hb h.1 h.2.1 (Cap.envelope_ok hx.2.1) hx.2.2

theorem azimuth_id (T : Tilt) {R : Frame} (hR : Interior R) :
    Phase.x R^2 = xCoord T.rot (rect T.rot R).1 (rect T.rot R).2 ^ 2 *
      (1-Hats.height R^2)⁻¹ := by
  have hd : 0 ≤ 1-Hats.height R^2 := by nlinarith only [hR.height.1,hR.height.2]
  rw [rect_height T.rot R,mul_pow,fold_sq,one_mul] at hd ⊢
  rw [rect_cos T.rot R,div_pow,mul_pow,fold_sq,one_mul,Real.sq_sqrt hd,div_eq_mul_inv]

theorem Correct.angle {g : Base} {P : Position} {W : Window} (h : Correct g P W)
    {T : Tilt} {R : Frame} (v : W.Holds T R) (hR : Interior R) :
    P.angle.interval.Holds (Phase.x R ^ 2) := by
  have zero : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  have hz : P.z.interval.Holds (Hats.height R) := h.z.symm ▸ v.z
  have hx : P.num.interval.Holds (xCoord T.rot (rect T.rot R).1 (rect T.rot R).2) :=
    h.x.symm ▸ v.X
  rw [Position.angle]
  split
  · next e =>
    rw [Fast.Word.clamp_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,Fast.Word.positive_ok]
    refine Holds.clamp ?_ zero
    rw [azimuth_id T hR,sq,sq]
    rw [Fast.Word.a_ok,Fast.Word.sub_ok,Fast.Word.one_ok,Fast.Word.prod_ok] at e
    simp only [Fast.Word.sub_ok,Fast.Word.one_ok,Fast.Word.prod_ok]
    exact (hx.mul hx).mul (holds_positive (one_ok.sub (hz.mul hz)) e)
  · have hw : (Fast.Word.one.clamp.hull Fast.Word.zero).interval =
        ⟨0,Fixed.unit⟩ := by rfl
    rw [hw]
    exact ⟨by change real 0 ≤ _; rw [real_zero]; exact zero.1,by
      change _ ≤ real Fixed.unit
      rw [show real Fixed.unit = 1 by exact div_self unit_cast.ne']
      exact zero.2⟩

theorem Correct.weights {g : Base} {P : Position} {W : Window} (h : Correct g P W)
    {T : Tilt} {R : Frame} (v : W.Holds T R) (hR : Interior R) :
    Phase.x R^2 ∈ Icc (P.weights.low:ℝ) (P.weights.high:ℝ) := by
  simp only [Position.weights,rat_eq]
  exact h.angle v hR

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
