import N18.Radial.ChartTinyArchWeighted

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta Real


def sine2 (y : ℝ) := Real.sin (π*y)^2
def bar (n : ℝ) (y : ℝ) := Real.cos (n*π*y)
def chord (n a b : ℝ) := (Real.sin (n*π*b)-Real.sin (n*π*a))/(n*π)
def first (a b : ℝ) := ((b-a)-chord 2 a b)/2
def second (a b : ℝ) := (3*(b-a)-4*chord 2 a b+chord 4 a b)/8

theorem int_chord {n : ℝ} (hn : 0 < n) {a b : ℝ} (h : a ≤ b) :
    (∫ y in Icc a b, bar n y) = chord n a b := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  unfold bar chord
  rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_pos hn pi_pos).ne',integral_cos]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem sine_cont : Continuous sine2 := by unfold sine2; fun_prop

theorem first_eq {a b : ℝ} (h : a ≤ b) :
    (∫ y in Icc a b, sine2 y) = first a b := by
  have he (y : ℝ) : sine2 y = (1-bar 2 y)/2 := by
    rw [sine2,bar,mul_assoc,Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq (π*y)]
  have hi : IntegrableOn (bar 2) (Icc a b) volume :=
    (show Continuous (bar 2) by unfold bar; fun_prop).integrableOn_Icc
  have hi0 (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Icc a b) volume := continuous_const.integrableOn_Icc
  simp_rw [he]
  rw [integral_div,integral_sub (hi0 _) hi,int_chord (by norm_num) h,
    setIntegral_const,Real.volume_real_Icc_of_le h,smul_eq_mul,mul_one]
  rfl

theorem second_eq {a b : ℝ} (h : a ≤ b) :
    (∫ y in Icc a b, sine2 y ^ 2) = second a b := by
  have he (y : ℝ) : sine2 y^2 = (3-4*bar 2 y+bar 4 y)/8 := by
    have g : Real.cos (2*π*y) = 1-2*sine2 y := by
      rw [sine2,mul_assoc,Real.cos_two_mul]
      linarith only [Real.sin_sq_add_cos_sq (π*y)]
    rw [bar,bar,show 4*π*y=2*(2*π*y) by ring,Real.cos_two_mul,g]
    ring
  have hi (n : ℝ) : IntegrableOn (bar n) (Icc a b) volume :=
    (show Continuous (bar n) by unfold bar; fun_prop).integrableOn_Icc
  have f := (hi 2).const_mul (4:ℝ)
  have hi0 (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Icc a b) volume := continuous_const.integrableOn_Icc
  have hn : IntegrableOn (fun y => 3-4*bar 2 y) (Icc a b) volume := (hi0 3).sub f
  simp_rw [he]
  rw [integral_div,integral_add hn (hi _),
    integral_sub (hi0 _) f,integral_const_mul,int_chord (by norm_num) h,
    int_chord (by norm_num) h,setIntegral_const,Real.volume_real_Icc_of_le h,smul_eq_mul,second]
  ring

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
