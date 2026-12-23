import N18.Radial.ChartTinyDeltaVane
import N18.Radial.ChartTinyArchOrbitRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval
set_option maxRecDepth 2048

theorem Correct.longitude_span {g : Base} {P : Position} {W : Window} (h : Correct g P W)
    {T : Tilt} {R : Frame} (v : W.Holds T R) :
    (Vane.longitude P).interval.Holds (Phase.x R) := by
  have u := one_ok.sym (show |Phase.x R| ≤ 1 by rw [← longitude_eq]; exact Real.abs_cos_le_one _)
  rw [Vane.longitude]
  split
  · next e =>
    rw [Fast.Word.a_ok,Fast.Word.normal_ok,h.z] at e
    rw [Fast.Word.intersect_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,
      Fast.Word.positive_ok,Fast.Word.sym_ok,Fast.Word.one_ok,
      Fast.Word.normal_ok,h.z,h.e,h.x]
    refine Holds.inter ?_ u
    have d := v.z.normal (by rw [abs_of_nonneg (show 0 ≤ Hats.height R from abs_nonneg _)]
                             exact zed_bound R)
    rw [rect_height T.rot R,mul_pow,fold_sq,one_mul] at d
    rw [rect_cos T.rot R,div_eq_mul_inv]
    exact (v.E.mul v.X).mul (holds_positive d e)
  rw [Fast.Word.sym_ok,Fast.Word.one_ok]
  exact u

theorem hold_rat {a : Fast.Word} {x : ℝ} (h : a.interval.Holds x) :
    x ∈ Icc (rat a.a:ℝ) (rat a.b:ℝ) := by
  simp only [rat_eq,Fast.Word.a_ok,Fast.Word.b_ok]
  exact h

theorem Correct.longitude {g : Base} {P : Position} {W : Window} (h : Correct g P W)
    {T : Tilt} {R : Frame} (v : W.Holds T R) :
    Phase.x R ∈ Icc (rat (Vane.longitude P).a:ℝ) (rat (Vane.longitude P).b:ℝ) := by
  exact hold_rat (a := Vane.longitude P) (h.longitude_span v)

theorem vane_roof {y : Fast.Word} {x : ℝ}
    (h : x ∈ Icc (rat y.a:ℝ) (rat y.b:ℝ)) (a b : ℚ) :
    ((1+x)*a + (1-x)*b)/2 ≤ (Vane.roof y a b:ℝ) := by
  simp only [Vane.roof,Vane.mix,Rat.cast_max,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one]
  rcases le_total (a:ℝ) b with g|g
  · exact le_max_of_le_left (by linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr g)])
  exact le_max_of_le_right (by linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr g)])

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
