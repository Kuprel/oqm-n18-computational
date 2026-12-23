import N18.Radial.ChartTinyArchTrig

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta Real


def wave (l u : ℝ) (j : Fin 3) (t : ℝ) :=
  ![(u*t)^2/2,u*t*(1-l*t),(1-l*t)^2/2] j

def signal (l u : ℝ) (j : Fin 3) (y : ℝ) := wave l u j (sine2 y)

def moment (l u : ℝ) (j : Fin 3) (a b : ℝ) :=
  ![u^2*second a b/2,u*(first a b-l*second a b),
     ((b-a)-2*l*first a b+l^2*second a b)/2] j

theorem signal_cont (l u : ℝ) (j : Fin 3) : Continuous (signal l u j) := by
  unfold signal
  fin_cases j <;> simp [wave,sine2] <;> fun_prop

theorem signal_nn {l u : ℝ} (hl : l ≤ 1) (hu : 0 ≤ u) (j : Fin 3) (y : ℝ) :
    0 ≤ signal l u j y := by
  have h0 : 0 ≤ sine2 y := sq_nonneg _
  have h1 : sine2 y ≤ 1 := by
    unfold sine2; nlinarith only [Real.sin_sq_add_cos_sq (π*y),sq_nonneg (Real.cos (π*y))]
  have h2 := sub_nonneg.mpr ((mul_le_of_le_one_left h0 hl).trans h1)
  fin_cases j <;> simp [signal,wave] <;> positivity

theorem signal_mean {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a ≤ b)
    (l u : ℝ) (j : Fin 3) :
    (∫ y in Icc a b, signal l u j y ∂unitLaw) = moment l u j a b := by
  rw [unitLaw,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb)]
  have e (x y z : ℝ) :
      (∫ t in Icc a b, x + y*sine2 t + z*sine2 t^2) =
        x*(b-a) + y*first a b + z*second a b := by
    have h₀ : IntegrableOn (fun _ => x) (Icc a b) volume := continuous_const.integrableOn_Icc
    have h₁ : IntegrableOn (fun t => y*sine2 t) (Icc a b) volume := (sine_cont.integrableOn_Icc (a := a) (b := b)).const_mul y
    have h₂ : IntegrableOn (fun t => z*sine2 t^2) (Icc a b) volume := ((sine_cont.pow 2).integrableOn_Icc (a := a) (b := b)).const_mul z
    have hh : IntegrableOn (fun t => x + y*sine2 t) (Icc a b) volume := h₀.add h₁
    rw [integral_add hh h₂,integral_add h₀ h₁,integral_const_mul,integral_const_mul,
      first_eq h,second_eq h,setIntegral_const,Real.volume_real_Icc_of_le h,smul_eq_mul]
    ring
  suffices t : ∃ x y z, (∀ t, signal l u j t = x+y*sine2 t+z*sine2 t^2) ∧
      moment l u j a b = x*(b-a)+y*first a b+z*second a b by
    obtain ⟨x,y,z,r,v⟩ := t
    simp_rw [r,e,v]
  fin_cases j
  · refine ⟨0,0,u^2/2,?_,?_⟩ <;> simp [signal,moment,wave] <;> intros <;> ring
  · refine ⟨0,u,-u*l,?_,?_⟩ <;> simp [signal,moment,wave] <;> intros <;> ring
  · refine ⟨1/2,-l,l^2/2,?_,?_⟩ <;> simp [signal,moment,wave] <;> intros <;> ring

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
