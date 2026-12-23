import N18.Radial.ChartTinyDeltaAngle
import N18.Radial.ChartTinyArchMoment
import N18.Radial.ChartTinyNativeTransfer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta Real


open Fixed Fixed.Interval

theorem rat_eq (x : ℤ) : (rat x:ℝ) = real x := by
  simp only [rat,Rat.cast_div,Rat.cast_intCast]
  rfl

theorem cosine_eq (n i : ℕ) :
    (TinyNative.Delta.cosine n i).interval = Dyadic.cosine n i := by
  induction n generalizing i with
  | zero => simp only [TinyNative.Delta.cosine,Dyadic.cosine]; split <;> simp
  | succ n ih =>
    rw [TinyNative.Delta.cosine,Dyadic.cosine]
    split <;> simp [halve,Dyadic.halve,ih]

theorem cosine_ok {n i : ℕ} (hi : i ≤ 2^n) :
    (TinyNative.Delta.cosine n i).interval.Holds (cos (π*Dyadic.grid n i)) := by
  rw [cosine_eq]
  exact Dyadic.cosine_ok n i hi

theorem pi_inv : piInv.interval.Holds (π⁻¹) := by
  have e (l u : ℚ) : (TinyNative.Cap.envelope l u).interval = Cap.envelope l u := by
    simp [TinyNative.Cap.envelope,Cap.envelope,Native.coefficient_eq]
  rw [piInv,e]
  apply Cap.envelope_ok
  rw [inv_eq_one_div]
  push_cast
  constructor
  · rw [le_div_iff₀ pi_pos]; linarith only [pi_lt_d20]
  · rw [div_le_iff₀ pi_pos]; linarith only [pi_gt_d20]

theorem sine_two {W : Fast.Word} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : W.interval.Holds (cos (π*x))) :
    (sineTwice W).interval.Holds (sin (2*π*x)) := by
  have hs := h.normal (abs_cos_le_one _)
  have hn : 0 ≤ sin (π*x) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le hx.1) (mul_le_of_le_one_right pi_pos.le hx.2)
  rw [← Real.sin_sq,Real.sqrt_sq hn] at hs
  rw [mul_assoc,sin_two_mul,mul_assoc]
  simpa [sineTwice] using (hs.mul h).two

theorem sine_four {W : Fast.Word} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : W.interval.Holds (cos (π*x))) :
    (sineFour W).interval.Holds (sin (4*π*x)) := by
  have hc := ((h.mul h).two).sub one_ok
  rw [← sq,← cos_two_mul,← mul_assoc] at hc
  rw [show 4*π*x = 2*(2*π*x) by ring,sin_two_mul,mul_assoc]
  simpa [sineFour] using ((sine_two hx h).mul hc).two

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
