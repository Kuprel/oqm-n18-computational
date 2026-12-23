import N18.Radial.ChartTinyFocusActive
import N18.Radial.ChartTinyArchVaneEstimate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

theorem longitude_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (Vane.longitude (B.point g)).interval.Holds (Phase.x x.1.1) := by
  have u := one_ok.sym (show |Phase.x x.1.1| ≤ 1 by
    rw [← longitude_eq]; exact Real.abs_cos_le_one _)
  rw [Vane.longitude]
  split
  · next e =>
    rw [Fast.Word.a_ok,Fast.Word.normal_ok] at e
    rw [Fast.Word.intersect_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,
      Fast.Word.positive_ok,Fast.Word.sym_ok,Fast.Word.one_ok,Fast.Word.normal_ok]
    refine Holds.inter ?_ u
    have d := (z_ok h hg hx).normal (by rw [abs_of_nonneg
      (show 0 ≤ Hats.height x.1.1 from abs_nonneg _)]; exact zed_bound _)
    rw [B.L.longitude hg.1 hx.1,B.L.capX hg.1 hx.1,div_eq_mul_inv]
    exact ((B.e_ok g).mul (num_ok h hg hx)).mul (Arch.holds_positive d e)
  rw [Fast.Word.sym_ok,Fast.Word.one_ok]
  exact u

theorem angle_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.point g).angle.interval.Holds (Phase.x x.1.1 ^ 2) := by
  have zero : Phase.x x.1.1^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  have hz := z_ok h hg hx
  have hp := num_ok h hg hx
  rw [Position.angle]
  split
  · next e =>
    rw [Fast.Word.clamp_ok,Fast.Word.prod_ok,Fast.Word.prod_ok,Fast.Word.positive_ok]
    refine Holds.clamp ?_ zero
    have hd : 0 ≤ 1-Hats.height x.1.1^2 := by
      nlinarith only [hx.2.1.height.1,hx.2.1.height.2]
    rw [B.L.longitude hg.1 hx.1,B.L.capX hg.1 hx.1,div_pow,mul_pow,sign_sq,one_mul,
      Real.sq_sqrt hd,div_eq_mul_inv,sq,sq]
    rw [Fast.Word.a_ok,Fast.Word.sub_ok,Fast.Word.one_ok,Fast.Word.prod_ok] at e
    simp only [Fast.Word.sub_ok,Fast.Word.one_ok,Fast.Word.prod_ok]
    exact (hp.mul hp).mul (Arch.holds_positive (one_ok.sub (hz.mul hz)) e)
  have hw : (Fast.Word.one.clamp.hull Fast.Word.zero).interval = ⟨0,Fixed.unit⟩ := rfl
  rw [hw]
  exact ⟨by change real 0 ≤ _; rw [real_zero]; exact zero.1,by
    change _ ≤ real Fixed.unit
    rw [show real Fixed.unit = 1 by exact div_self unit_cast.ne']
    exact zero.2⟩

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
