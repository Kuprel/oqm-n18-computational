import N18.Radial.ChartRimBranch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers 


open Pole
namespace Cell

def floorPart (l : ℚ) := if 352/1000000 < l then (l-352/1000000)/l else 0

theorem floorPart_nn (l : ℚ) : 0 ≤ floorPart l := by
  unfold floorPart
  split
  next h => exact div_nonneg (sub_nonneg.mpr h.le) (by linarith)
  exact le_rfl

theorem floorPart_bound {l : ℚ} {x z : ℝ} (h : (l:ℝ) ≤ x)
    (hz : |z-x| ≤ 352/1000000) (hn : 0 ≤ z) : floorPart l * x ≤ z := by
  unfold floorPart
  split
  next e =>
    have a : (352:ℝ)/1000000 < l := by simpa using (Rat.cast_lt.mpr e : ((352/1000000:ℚ):ℝ) < l)
    have lp : (0:ℝ) < l := by linarith only [a]
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ lp]
    have b := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 lp.le
    linarith only [b,h]
  simpa using hn

def northFee (l a : ℚ) :=
  let r := max (157/200) a
  r + ((r-1/32)*(697/10000))*floorPart l

theorem northFee_ok {l a : ℚ} {x z c t D : ℝ} (hl : (l:ℝ) ≤ x) (hx : 0 ≤ x)
    (hz : |z-x| ≤ 352/1000000) (hn : 0 ≤ z)
    (hc : 697/10000 ≤ c) (ht : t ≤ 1/32*z)
    (hd : (a:ℝ) * (x+c*z) ≤ D) (hg : 157/200 * (x+c*z) ≤ D) :
    (northFee l a : ℝ) * x ≤ D - c*t := by
  let r := max (157/200:ℝ) (a:ℝ)
  have hp : (0:ℝ) ≤ c := by linarith only [hc]
  have ht' : 0 ≤ r - 1/32 := by
    linarith only [show 157/200 ≤ r from le_max_left _ _]
  have g : r * (x+c*z) ≤ D := by
    rw [show r = max (157/200) (a:ℝ) from rfl, max_mul_of_nonneg _ _ (by positivity)]
    exact max_le hg hd
  have b := mul_le_mul_of_nonneg_left
    (mul_le_mul hc (floorPart_bound hl hz hn) (mul_nonneg
      (Rat.cast_nonneg.mpr (floorPart_nn _)) hx) hp) ht'
  simp only [northFee,Rat.cast_add,Rat.cast_sub,Rat.cast_max,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_mul]
  change (r + ((r-1/32)*(697/10000))*(floorPart l:ℝ))*x ≤ _
  linarith only [b,g,mul_le_mul_of_nonneg_left ht hp]

end Cell

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
