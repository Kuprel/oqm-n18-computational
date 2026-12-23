import N18.Radial.ChartTinyArchVertex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

theorem ceiling_estimate {x y r : ℤ} (hx : 0 ≤ x) (hy : 0 < y) (hg : x ≤ r*y) :
    0 ≤ TinyNative.Delta.charge x y ∧ TinyNative.Delta.charge x y ≤ r := by
  rw [TinyNative.Delta.charge,if_pos hy]
  refine ⟨Int.ediv_nonneg (by omega) hy.le, ?_⟩
  by_contra! hr
  have h := mul_le_mul_of_nonneg_right (show r+1 ≤ (x+y-1)/y by omega) hy.le
  have e := Int.ediv_mul_add_emod (x+y-1) y
  have d := Int.emod_nonneg (x+y-1) hy.ne'
  rw [add_mul,one_mul] at h
  omega

theorem at_end {l a b r : ℤ} (hl : 0 < l) (hr : 0 ≤ r)
    (hg : (b:ℝ)*l - a ≤ ((r:ℝ)*TinyNative.Delta.scale^2)*l^2) :
    0 ≤ TinyNative.Delta.charge (max 0 (b*l-a)) (TinyNative.Delta.scale^2*l^2) ∧
    TinyNative.Delta.charge (max 0 (b*l-a)) (TinyNative.Delta.scale^2*l^2) ≤ r := by
  have hs : 0 < TinyNative.Delta.scale := by exact_mod_cast scale_pos
  apply ceiling_estimate (le_max_left ..) (by positivity)
  apply max_le (by positivity)
  rw [← mul_assoc]
  exact_mod_cast hg

theorem at_critical {a b r : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hg : (b:ℝ)*(2*a/b) - a ≤ ((r:ℝ)*TinyNative.Delta.scale^2)*(2*a/b)^2) :
    0 ≤ TinyNative.Delta.charge (b^2) (4*a*TinyNative.Delta.scale^2) ∧
    TinyNative.Delta.charge (b^2) (4*a*TinyNative.Delta.scale^2) ≤ r := by
  have hs : 0 < TinyNative.Delta.scale := by exact_mod_cast scale_pos
  apply ceiling_estimate (sq_nonneg _) (by positivity)
  have e : (b:ℝ)^2 ≤ r*(4*a*TinyNative.Delta.scale^2) := by
    have h : (0:ℝ) < b := by exact_mod_cast hb
    have t : (0:ℝ) < a := by exact_mod_cast ha
    field_simp at hg
    linarith only [hg]
  exact_mod_cast e

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
