import N18.Radial.ChartLatitudeFluxCorners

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

def fraction (n j : ℕ) : ℚ := -1 + (j:ℚ)*(2/((n+1:ℕ):ℚ))

theorem point_eq (T : Tilt) (n j : ℕ) :
    point T n j = (T.t+T.c*fraction n j)/(1+T.c*fraction n j*T.t) := by
  unfold point tick track fraction
  push_cast
  ring

theorem denominator (T : Tilt) (n j : ℕ) :
    0 < 1+T.c*fraction n j*T.t := by
  apply away
  unfold fraction
  push_cast
  have e := T.bias.1
  have f : 0 ≤ (j:ℝ)*(2/((n:ℝ)+1)) := by positivity
  linarith only [mul_nonneg e f]

def FareRow.supports (v : FareRow) (P : PatchBox) (n j : ℕ) :=
  P.check v.l (fraction n j) 1 && P.check v.r (fraction n (j+1)) (-1)

theorem FareRow.at_part {P : PatchBox} {T : Tilt} {n j : ℕ} {v : FareRow}
    (hv : v.valid) (h : P.contains T) (e : v.supports P n j = true) (b : Bool) :
    Travel (corner b) T (point T n j) (point T n (j+1)) (fun i => (v.fees b i : ℝ)) := by
  rw [FareRow.supports, Bool.and_eq_true] at e
  obtain ⟨hl,hr⟩ := e
  refine (hv T b).narrow ?_ ?_
  · rw [point_eq, le_div_iff₀ (denominator ..)]
    have u := PatchBox.compare h hl
    simp only [Rat.cast_one,one_mul] at u
    linarith only [u]
  · rw [point_eq, div_le_iff₀ (denominator ..)]
    have u := PatchBox.compare h hr
    simp only [Rat.cast_neg,Rat.cast_one,neg_one_mul] at u
    linarith only [u]

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
