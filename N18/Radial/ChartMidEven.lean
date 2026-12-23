import N18.Radial.ChartMidSpectrum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def evenPart (f : ℝ → ℝ) (x : ℝ) := (f x + f (-x))/2

theorem Spectrum.even_sum {N : ℕ} {f : ℝ → ℝ} (h : Spectrum N f) :
    ∃ a : Fin (N+1) → ℝ, ∀ x, evenPart f x = ∑ i, a i * co i.val x := by
  induction h with
  | cosine j e =>
    have hj := abs_le.mp e
    let k : Fin (N+1) := ⟨j.natAbs,by omega⟩
    refine ⟨fun i => if i = k then 1 else 0,?_⟩
    intro x
    have q : co k.val x = co j x := by
      have he : (k.val:ℤ) = j ∨ (k.val:ℤ) = -j := by dsimp [k]; omega
      rcases he with t|t <;> simp [t,co]
    simp [evenPart,ite_mul,q,show co j (-x) = co j x by simp [co]]
  | sine j _ => exact ⟨0,fun x => by simp [evenPart,si]⟩
  | @sum f g _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    refine ⟨a+b,?_⟩
    intro x
    simp only [Pi.add_apply,add_mul,sum_add_distrib,← ha,← hb,evenPart]
    ring
  | @times r f _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨fun i => r * a i,?_⟩
    intro x
    simp only [mul_assoc,← mul_sum,← ha,evenPart]
    ring

theorem co_cont (i : ℤ) : Continuous (co i) := by unfold co; fun_prop

theorem co_cross (i j : ℕ) :
    (∫ x in (0:ℝ)..π, co i x * co j x) =
      if i = j then (if i = 0 then π else π/2) else 0 := by
  have e (x : ℝ) : 2*(co i x * co j x) = co ((i:ℤ)-j) x + co ((i:ℤ)+j) x := by
    simp only [co,Int.cast_sub,Int.cast_add,sub_mul,add_mul,← two_mul_cos_mul_cos,mul_assoc]
  have h : 2*(∫ x in (0:ℝ)..π, co i x * co j x) =
      (if (i:ℤ)-j = 0 then π else 0) + (if (i:ℤ)+j = 0 then π else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [e]
    rw [intervalIntegral.integral_add ((co_cont _).intervalIntegrable _ _)
      ((co_cont _).intervalIntegrable _ _)]
    exact congrArg₂ (· + ·) (wave_mean _) (wave_mean _)
  split_ifs at h ⊢ <;> first | omega | linarith only [h]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
