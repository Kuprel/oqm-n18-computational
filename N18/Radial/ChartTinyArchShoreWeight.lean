import N18.Radial.ChartTinyDeltaShore
import N18.Radial.ChartTinyArchJetRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace ShoreBound
open Finset

theorem weight_ok {r : ℚ} (hr : 0 ≤ r) (j : Fin 3) : Shore.weight r j ∈ Icc (0:ℚ) 1 := by
  rw [Shore.weight]
  split
  · next h =>
    refine ⟨le_min zero_le_one ?_,min_le_left ..⟩
    unfold Shore.basis
    split
    · exact h.2.1
    split
    · exact h.2.2.1
    exact h.2.2.2
  exact Skewed.weight_ok hr j

def w (r : ℚ) (i : Fin 3) : ℝ := Shore.weight r i

theorem quartic (r s x : ℝ) (hr : 0 ≤ r) (hs : 0 < s) (hx : r ≤ x) :
    let d := 2*s*(r+s)^2
    let a := r*(r+2*s)*s^2/d
    let b := a+(r^2+2*r*s+3*s^2)/(2*d)
    let c := 1-(1-r)*(1-s)^2*(1+r+2*s)/d
    (1-x^2)^2 * a + 2*(1-x^2)*x^2 * b + (x^2)^2 * c ≤ x := by
  dsimp only
  rw [← sub_nonneg]
  have h : 0 < 2*s*(r+s)^2 := by positivity
  refine le_trans (div_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-s)))
      (show 0 ≤ x+r+2*s from by linarith)) h.le) (le_of_eq ?_)
  field_simp
  ring

theorem limit {r : ℚ} {x : ℝ} (hr : 0 ≤ r) (hx : (r:ℝ) ≤ x) (ux : x ≤ 1) :
    (1-x^2)^2 * w r 0 + 2*(1-x^2)*x^2 * w r 1 + (x^2)^2 * w r 2 ≤ x := by
  by_cases ok : Shore.safe r
  · have h : 0 ≤ (r:ℝ) := Rat.cast_nonneg.mpr hr
    have e := quartic r (Shore.tap r) x h (Rat.cast_pos.mpr ok.1) hx
    have m : 0 ≤ 2*(1-x^2)*x^2 :=
      mul_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (pow_le_one₀ (h.trans hx) ux))) (sq_nonneg _)
    have lh (i : Fin 3) : w r i ≤ Shore.basis r i := by
      simp only [w,Shore.weight,if_pos ok]
      exact Rat.cast_le.mpr (min_le_right ..)
    refine le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (lh 0) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (lh 1) m))
      (mul_le_mul_of_nonneg_left (lh 2) (sq_nonneg _))) ?_
    norm_num [Shore.basis,Shore.middle,Shore.edge,Shore.origin,Shore.den]
    exact e
  simp only [w,Shore.weight,if_neg ok]
  exact Skewed.limit hr hx

end ShoreBound

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
