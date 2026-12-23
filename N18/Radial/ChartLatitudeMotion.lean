import N18.Radial.ChartLatitudeTileCover

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

/-- The horizontal coordinate is used to subdivide the rotating axis.
One factor of 1 / w accounts for all the first-order motion. -/
theorem sine_identity (D E : Rotation) :
    sine D E * (D.w+E.w) = (1+cosine D E)*(E.h-D.h) := by
  unfold sine cosine
  linear_combination E.h*D.norm - D.h*E.norm

theorem cosine_plus (D E : Rotation) :
    (D.h+E.h)^2 + (D.w+E.w)^2 = 2*(1+cosine D E) := by
  unfold cosine
  linear_combination D.norm + E.norm

theorem loss_identity {D E : Rotation} (hw : 0 < D.w+E.w) :
    (1-cosine D E)*(D.w+E.w)^2 = (1+cosine D E)*(E.h-D.h)^2 := by
  have hc : 0 < 1 + cosine D E := by
    linarith only [cosine_plus D E,sq_nonneg (D.h+E.h),sq_pos_of_pos hw]
  apply mul_left_cancel₀ hc.ne'
  have ht := congrArg (· ^ 2) (sine_identity D E)
  linear_combination ht - (D.w+E.w)^2 * norm_step D E

theorem horizontal {D E : Rotation} {μ : ℝ}
    (hm : 0 < μ) (hd : μ ≤ D.w) (he : μ ≤ E.w) (h : D.h ≤ E.h) :
    sine D E ∈ Icc 0 ((E.h-D.h)/μ) ∧
    1-cosine D E ≤ ((E.h-D.h)/μ)^2 := by
  have hw : 0 < D.w+E.w := add_pos (hm.trans_le hd) (hm.trans_le he)
  have hh := sub_nonneg.mpr h
  have hc : 0 < 1 + cosine D E := by
    linarith only [cosine_plus D E,sq_nonneg (D.h+E.h),sq_pos_of_pos hw]
  have ht : 1+cosine D E ≤ 2 := by linarith only [loss_nn D E]
  have hs : 0 ≤ sine D E := by
    apply nonneg_of_mul_nonneg_left _ hw
    rw [sine_identity]
    exact mul_nonneg hc.le hh
  have hw' : 2*μ ≤ D.w+E.w := by linarith only [hd,he]
  refine ⟨⟨hs,(le_div_iff₀ hm).mpr ?_⟩,?_⟩
  · have g := mul_le_mul_of_nonneg_left hw' hs
    rw [sine_identity] at g
    linarith only [g,mul_le_mul_of_nonneg_right ht hh]
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hm)]
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ 2*μ by positivity) hw' 2) (loss_nn D E)
  rw [loss_identity hw] at g
  linarith only [g,mul_le_mul_of_nonneg_right ht (sq_nonneg (E.h-D.h)),sq_nonneg (E.h-D.h)]

theorem short_stride {D E : Rotation} {μ δ : ℝ}
    (hm : 0 < μ) (hd : μ ≤ D.w) (he : μ ≤ E.w) (h : D.h ≤ E.h)
    (hε : D.ε = E.ε) (hs : (E.h-D.h)/μ ≤ δ) (ht : δ ≤ 1/10) :
    Stride D E (δ*((E.h-D.h)/μ)) ((E.h-D.h)/μ) := by
  have hn := div_nonneg (sub_nonneg.mpr h) hm.le
  obtain ⟨hsin,hcos⟩ := horizontal hm hd he h
  refine ⟨hε,?_,hsin,?_⟩
  · rw [sq] at hcos
    exact hcos.trans (mul_le_mul_of_nonneg_right hs hn)
  linarith only [hs,ht,mul_le_mul_of_nonneg_right ht hn]

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
