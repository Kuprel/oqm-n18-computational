import N18.Radial.MeshMeasure

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Hats

def span : ℝ := π/2
theorem span_pos : 0 < span := by unfold span; positivity

def leg (l t : ℝ) := ramp l (t/span) * cos t

theorem leg_cont (l : ℝ) : Continuous (leg l) := by
  unfold leg ramp
  fun_prop

theorem primitive (l x : ℝ) :
    HasDerivAt (fun u => (u/span-l)*sin u+cos u/span) ((x/span-l)*cos x) x := by
  convert ((((hasDerivAt_id' x).div_const span).sub_const l).mul (hasDerivAt_sin x)).add
    ((hasDerivAt_cos x).div_const span) using 1
  all_goals first | rfl | ring

theorem leg_integral {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..span, leg l t) = 1-l-cos (l*span)/span := by
  have hs := span_pos
  have l₀ : 0 ≤ l*span := mul_nonneg hl.1 hs.le
  have l₁ : l*span ≤ span := mul_le_of_le_one_left hs.le hl.2
  have h₀ : (∫ t in (0:ℝ)..l*span, leg l t) = 0 := by
    have h : (∫ t in (0:ℝ)..l*span, leg l t) = ∫ _t in (0:ℝ)..l*span, (0:ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le l₀]
      intro t ht
      rw [leg,ramp,max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr ht.2)),zero_mul]
    simpa using h
  have h₁ : (∫ t in l*span..span, leg l t) =
      ∫ t in l*span..span, (t/span-l)*cos t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le l₁]
    intro t ht
    rw [leg,ramp,max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hs).mpr ht.1))]
  have eg := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u => (u/span-l)*sin u+cos u/span) (f':=fun t => (t/span-l)*cos t)
    (a:=l*span) (b:=span) (fun x _ => primitive l x)
    ((show Continuous (fun t => (t/span-l)*cos t) by fun_prop).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((leg_cont l).intervalIntegrable 0 (l*span)) ((leg_cont l).intervalIntegrable (l*span) span),
    h₀,zero_add,h₁,eg,div_self hs.ne',mul_div_cancel_right₀ _ hs.ne',
    show sin span = 1 from sin_pi_div_two,show cos span = 0 from cos_pi_div_two]
  ring

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
