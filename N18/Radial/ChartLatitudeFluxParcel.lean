import N18.Radial.ChartLatitudeFluxDivide
import N18.Radial.ChartTinyFocusVelocity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open TinyNative.Delta TinyNative.Delta.Shifted

theorem star_u_pos (T : Tilt) (h : T.t < 1) (a : Bool) : 0 < (T.starRotation a).w := by
  refine div_pos ?_ (T.den_pos a)
  apply mul_pos
  · exact Real.sqrt_pos.mpr (by nlinarith only [T.bias.1,T.bias.2])
  exact Real.sqrt_pos.mpr (by nlinarith only [T.tilt.1,h])

def parcel (T : Tilt) (n j : ℕ) : ℝ :=
  (T.starRotation false).h+j*(T.c*(reach T/(n+1:ℕ)))

theorem FreeBound.of_parcels {T : Tilt} {n : ℕ} {K : Bank.Rates}
    {v : ℕ → Axis → ℝ} {w : Axis → ℝ} (h : T.t < 1)
    (hv : ∀ j < n+1, Fare K (parcel T n j) (parcel T n (j+1)) (v j))
    (hp : ∀ i, (reach T/(n+1:ℕ)) * ∑ j ∈ Finset.range (n+1), v j i ≤ w i) :
    FreeBound T K w := by
  have h0 : 0 ≤ T.c*(reach T/(n+1:ℕ)) :=
    mul_nonneg T.bias.1 (div_nonneg (reach_nn _) (by positivity))
  have he : (T.starRotation true).h =
      (T.starRotation false).h+((n+1:ℕ):ℝ)*(T.c*(reach T/(n+1:ℕ))) := by
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    rw [mul_left_comm _ T.c,mul_div_cancel₀ _ hn,← span_star]
    ring
  refine (Fare.divide (n:=n) (v:=v) (star_u_pos T h false) (star_u_pos T h true)
    rfl rfl h0 he hv).paid fun i => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp i) T.bias.1

theorem Fare.of_meter {l r δ μ : ℚ} {n : ℕ} {K : Bank.Rates}
    {U : Axis → Axis → ℚ} {v : Axis → ℝ}
    (hk : ∀ i j, K i j ≤ (U i j:ℝ)) (hm : 0 < μ) (hs : 0 < δ)
    (hd : δ ≤ 1/10) (hl : μ^2 ≤ 1-l^2) (hr : μ^2 ≤ 1-r^2)
    (hv : ∀ i, ((Meter.flux Pole.Native.table (intervalSlice l r δ n) U).get i:ℝ) / μ ≤ v i) :
    Fare K l r v := by
  have hm' : (0:ℝ) < μ := by exact_mod_cast hm
  have hd' : (δ:ℝ) ≤ 1/10 := by
    have e : (δ:ℝ) ≤ ((1/10:ℚ):ℝ) := Rat.cast_le.mpr hd
    push_cast at e
    exact e
  refine (Speed.of_meter hm' hd' (interval_contains l r δ n hm') hk).fare hm' ?_ hd'
    (fare_square ?_ ?_) hv
  · exact_mod_cast hs
  · exact_mod_cast hl
  · exact_mod_cast hr


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
