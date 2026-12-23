import N18.Radial.ChartLatitudeFluxTrip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

def point (T : Tilt) (n j : ℕ) := track T (tick (-T.c) (2*T.c/((n+1:ℕ):ℝ)) j)

theorem Travel.bound {K : Bank.Rates} {T : Tilt} {n : ℕ}
    {v : ℕ → Axis → ℝ} {w : Axis → ℝ} (h : T.t < 1)
    (hv : ∀ j < n+1, Travel K T (point T n j) (point T n (j+1)) (v j))
    (hp : ∀ i, (2/((n+1:ℕ):ℝ)/(1-T.c^2)) * ∑ j ∈ Finset.range (n+1), v j i ≤ w i) :
    FreeBound T K w := by
  have hh : 0 ≤ 2*T.c/((n+1:ℕ):ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) T.bias.1) (by positivity)
  have he : tick (-T.c) (2*T.c/((n+1:ℕ):ℝ)) (n+1) = T.c := by
    rw [tick,mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]
    ring
  have h₀ : track T (-T.c) = (T.starRotation false).h := by
    simp [track,Tilt.starRotation,Tilt.den,sign]
  have h₁ : track T (tick (-T.c) (2*T.c/((n+1:ℕ):ℝ)) (n+1)) =
      (T.starRotation true).h := by
    rw [he]
    simp [track,Tilt.starRotation,Tilt.den,sign]
  refine (Travel.divide (v:=v) (n:=n) le_rfl he.le hh h₀ h₁ (star_u_pos T h false)
    (star_u_pos T h true) rfl rfl hv).paid ?_
  intro i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hp i) T.bias.1)
  ring

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
