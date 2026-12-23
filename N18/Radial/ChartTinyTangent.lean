import N18.Radial.ChartTinyDrift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Real Mesh Fixed Fixed.Interval


namespace Tilt
variable (T : Tilt) (R : Frame)

/-- Height on the central geodesic of the chart, at the same angle
as R. This is independent of the radial variable. -/
def tangent := |T.rot.w * cos (π*(rect T.rot R).2)|

theorem tangent_nn : 0 ≤ T.tangent R := abs_nonneg _

theorem tangent_close : |T.tangent R - Hats.height R| ≤ 2*T.xi R := by
  let r := (rect T.rot R).1
  let q := Real.cos (π*(rect T.rot R).2)
  let u := √(1-r^2)
  have hr : r ∈ Icc (0:ℝ) 1 := (rect_range ..).1
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : u^2 = 1-r^2 := Real.sq_sqrt (by nlinarith only [hr.1,hr.2])
  have ha : |1-u| ≤ r := by
    rw [abs_le]
    constructor
    · nlinarith only [hs,hr.1,sq_nonneg r]
    · nlinarith only [hs,hr.1,hr.2,hu]
  have hw : |T.rot.h| + |T.rot.w| ≤ 2*T.k := by
    have h : (|T.rot.h| + |T.rot.w|)^2 ≤ 2*(|T.rot.h|^2 + |T.rot.w|^2) := by
      nlinarith only [sq_nonneg (|T.rot.h|-|T.rot.w|)]
    rw [sq_abs,sq_abs,T.rot.norm] at h
    nlinarith only [h,T.k_low]
  have he : |foldSign T.rot R| = 1 := by
    rcases sq_eq_one_iff.mp (fold_sq T.rot R) with e|e <;> simp [e]
  have hz : Hats.height R = |T.rot.h*r+T.rot.w*(u*q)| := by
    have m : |Hats.height R| = Hats.height R := abs_of_nonneg (abs_nonneg _)
    rw [← m,rect_height T.rot R,abs_mul,he,one_mul]
    rfl
  rw [hz]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  change |T.rot.w*q-(T.rot.h*r+T.rot.w*(u*q))| ≤ _
  rw [show T.rot.w*q-(T.rot.h*r+T.rot.w*(u*q)) =
      T.rot.w*((1-u)*q) - T.rot.h*r by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (1-u),abs_mul T.rot.h,abs_of_nonneg hr.1]
  have v : |1-u| * |q| ≤ r :=
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ha
  refine (add_le_add (mul_le_mul_of_nonneg_left v (abs_nonneg T.rot.w)) le_rfl).trans ?_
  rw [← add_mul,add_comm]
  simpa only [xi,r,mul_assoc] using mul_le_mul_of_nonneg_right hw hr.1

theorem tangent_scaled :
    |T.c*T.tangent R - T.c*Hats.height R| ≤ 2*T.c*T.xi R := by
  rw [← mul_sub, abs_mul, abs_of_nonneg T.bias.1]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left (T.tangent_close R) T.bias.1

theorem north_charge (hR : Interior R) (S : Source) {d : ℝ} (hd : d ≠ 0)
    {A a L v : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hL : 0 ≤ L) (hl : L ≤ 2*a)
    (discount : a ≤ A*(1-4*T.c)) (fee : v ≤ L * (T.c * Hats.height R))
    (rate : ∀ b, A ≤ T.rate .axis R b S d) :
    net a L (T.c*T.tangent R) (T.xi R) ≤
      surface S.law d T.c T.t true true (latitude R) (longitude R) - v := by
  have h := T.flat_le .axis R true hR S hd hA rate
  rw [T.north_offset,T.north_radius] at h
  exact (net_scaled ha hL hl (mul_nonneg T.bias.1 (abs_nonneg _)) (T.xi_range R).1
    T.bias.1 (T.tangent_scaled R) discount hA).trans (sub_le_sub h fee)

end Tilt

def Window.tangent (W : Window) := (modulus (W.w.mul W.lon)).clamp

theorem Window.Holds.tangent {W : Window} {T : Tilt} {R : Frame}
    (h : W.Holds T R) : W.tangent.Holds (T.tangent R) := by
  refine (modulus_ok (h.w.mul h.2.2.2)).clamp ⟨T.tangent_nn R,?_⟩
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  nlinarith only [sq_abs T.rot.w,T.rot.norm,sq_nonneg T.rot.h]

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
