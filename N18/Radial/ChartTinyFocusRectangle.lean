import N18.Radial.ChartTinyFocusRotation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

namespace Captured

variable {D : Curvature.Rotation} {R : Frame} {P : Position}

theorem longitude (h : Captured D R P) : (Vane.longitude P).interval.Holds (Phase.x R) := by
  have u := one_ok.sym (show |Phase.x R| ≤ 1 by rw [← longitude_eq]; exact Real.abs_cos_le_one _)
  rw [Vane.longitude]
  split
  · next e =>
    rw [Fast.Word.a_ok,Fast.Word.normal_ok] at e
    rw [Fast.Word.intersect_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,
      Fast.Word.positive_ok,Fast.Word.sym_ok,Fast.Word.one_ok,Fast.Word.normal_ok]
    refine Holds.inter ?_ u
    have d := h.z.normal (by rw [abs_of_nonneg (show 0 ≤ Hats.height R from abs_nonneg _)]
                             exact zed_bound _)
    rw [rect_height D R,mul_pow,fold_sq,one_mul] at d
    rw [rect_cos D R,div_eq_mul_inv]
    exact (h.e.mul h.num).mul (Arch.holds_positive d e)
  rw [Fast.Word.sym_ok,Fast.Word.one_ok]
  exact u

theorem angle (h : Captured D R P) : P.angle.interval.Holds (Phase.x R ^ 2) := by
  have zero : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  rw [Position.angle]
  split
  · next e =>
    rw [Fast.Word.clamp_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,Fast.Word.positive_ok]
    refine Holds.clamp ?_ zero
    have hd : 0 ≤ 1-Hats.height R^2 := by
      unfold Hats.height
      nlinarith only [abs_nonneg (zed R),zed_bound R]
    have hid : Phase.x R^2 = xCoord D (rect D R).1 (rect D R).2 ^ 2 *
        (1-Hats.height R^2)⁻¹ := by
      rw [rect_height D R,mul_pow,fold_sq,one_mul] at hd ⊢
      rw [rect_cos D R,div_pow,mul_pow,fold_sq,one_mul,Real.sq_sqrt hd,div_eq_mul_inv]
    rw [hid,sq,sq]
    rw [Fast.Word.a_ok,Fast.Word.sub_ok,Fast.Word.one_ok,Fast.Word.prod_ok] at e
    simp only [Fast.Word.sub_ok,Fast.Word.one_ok,Fast.Word.prod_ok]
    exact (h.num.mul h.num).mul (Arch.holds_positive (one_ok.sub (h.z.mul h.z)) e)
  have hw : (Fast.Word.one.clamp.hull Fast.Word.zero).interval = ⟨0,Fixed.unit⟩ := rfl
  rw [hw]
  exact ⟨by change real 0 ≤ _; rw [real_zero]; exact zero.1,by
    change _ ≤ real Fixed.unit
    rw [show real Fixed.unit = 1 by exact div_self unit_cast.ne']
    exact zero.2⟩

theorem bound (h : Captured D R P) (s b : Bool) :
    Bound (Shifted.rectangle Pole.Native.table s b P) s b R := by
  have hz := Arch.hold_rat (a := P.z) h.z
  have hw : Phase.x R^2 ∈ Icc (P.weights.low:ℝ) P.weights.high :=
    Arch.hold_rat (a := P.angle) h.angle
  rw [Shifted.rectangle,Pole.Native.stash_eq]
  refine ⟨?_,?_⟩
  · exact Arch.encloses hz _ hw (Vector.replicate 3 0)
  dsimp only
  exact Arch.hold_rat (a := Vane.longitude P) h.longitude

end Captured

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
