import N18.Radial.ChartLatitudeFluxProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 8192

def intervalSlice (l r δ : ℚ) (n : ℕ) : Stream.Slice :=
  let h := TinyNative.Cap.envelope l r
  ⟨h,h.normal,δ,n⟩

theorem interval_contains (l r δ : ℚ) (n : ℕ) {μ : ℝ} (hm : 0 < μ) :
    Contains (intervalSlice l r δ n) l r μ := by
  intro D hl hr hd
  have ha : |D.h| ≤ 1 := by
    nlinarith only [D.norm,sq_nonneg D.w,sq_abs D.h,sq_nonneg (|D.h|-1)]
  have he : √(1-D.h^2) = D.w := by
    rw [show 1-D.h^2 = D.w^2 by linarith only [D.norm],Real.sqrt_sq (hm.le.trans hd)]
  have fh : (TinyNative.Cap.envelope l r).interval.Holds D.h := by
    rw [Cap.FastCheck.bound_eq]
    exact Cap.envelope_ok ⟨hl,hr⟩
  refine ⟨fh,?_⟩
  rw [intervalSlice,Fast.Word.normal_ok,← he]
  exact fh.normal ha

def reach (T : Tilt) := 2*(1-T.t^2)/(T.den false*T.den true)

theorem reach_nn (T : Tilt) : 0 ≤ reach T :=
  div_nonneg (mul_nonneg (by norm_num) (by rw [← T.s_sq];exact sq_nonneg _))
    (mul_pos (T.den_pos _) (T.den_pos _)).le

theorem span_star (T : Tilt) :
    (T.starRotation true).h - (T.starRotation false).h = T.c * reach T := by
  simp only [Tilt.starRotation,reach]
  have e := (T.den_pos true).ne'
  have f := (T.den_pos false).ne'
  field_simp
  norm_num [Tilt.den,sign]
  ring

theorem FreeBound.of_value {T : Tilt} {K : Bank.Rates} {U : Axis → Axis → ℚ}
    {l r δ : ℚ} {n : ℕ} {μ : ℝ} {w : Axis → ℝ}
    (hk : ∀ i j, K i j ≤ (U i j:ℝ))
    (hd : 0 < (δ:ℝ)) (hs : (δ:ℝ) ≤ 1/10)
    (hl : (l:ℝ) ≤ (T.starRotation false).h)
    (hr : (T.starRotation true).h ≤ (r:ℝ))
    (hm : 0 < μ) (hw : ∀ a, μ ≤ (T.starRotation a).w)
    (hp : ∀ i, (reach T / μ) *
      (Stream.value Pole.Native.table (intervalSlice l r δ n) (U i):ℝ) ≤ w i) :
    FreeBound T K w := by
  have hc := speed_of_value hm hs (interval_contains l r δ n hm) hk
  have hle : (T.starRotation false).h ≤ (T.starRotation true).h := by
    apply sub_nonneg.mp
    rw [span_star]
    exact mul_nonneg T.bias.1 (reach_nn _)
  refine (hc.arc hm hd hs hl hr hle (hw false) (hw true) rfl rfl).paid ?_
  intro i
  rw [span_star,mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp i) T.bias.1

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
