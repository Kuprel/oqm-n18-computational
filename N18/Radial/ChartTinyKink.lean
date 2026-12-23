import N18.Radial.ChartTinyCrest
import N18.Radial.ChartTinyFolded

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def leak (l u a w : ℝ) :=
  max 0 (w-max (l-a) (a-u)) + max 0 (w-(l+a))

private theorem kink {z t c : ℝ} (hc : |t|-|z| ≤ c) (hn : 0 ≤ c) :
    2*max z 0 ≤ max (z+t) 0 + max (z-t) 0 ∧
    max (z+t) 0 + max (z-t) 0 ≤ 2*max z 0 + c := by
  constructor
  · rcases le_total 0 z with h|h
    · rw [max_eq_left h]
      linarith only [le_max_left (z+t) 0,le_max_left (z-t) 0]
    rw [max_eq_right h]
    linarith only [le_max_right (z+t) 0,le_max_right (z-t) 0]
  have w : z + |t| ≤ 2*max z 0 + c := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h] at hc
      rw [max_eq_left h]
      linarith only [hc]
    rw [abs_of_nonpos h] at hc
    rw [max_eq_right h]
    linarith only [hc]
  rcases max_choice (z+t) 0 with h|h <;> rcases max_choice (z-t) 0 with k|k <;>
    rw [h,k] <;> linarith only [le_max_left z 0,le_max_right z 0,w,hn,le_abs_self t,neg_le_abs t]

theorem abs_ramp {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    Hats.ramp a |t| = max (t-a) 0 + max (-t-a) 0 := by
  rw [Hats.ramp]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,max_eq_right (by linarith only [h,ha] : -t-a ≤ 0),add_zero]
  rw [abs_of_nonpos h,max_eq_right (by linarith only [h,ha] : t-a ≤ 0),zero_add]

theorem reflect_ramp {l u a w x t : ℝ} (hx : x ∈ Icc l u) (ha : 0 ≤ a) (h0 : 0 ≤ x)
    (ht : |t| ≤ w) :
    2*Hats.ramp a x ≤ Hats.ramp a |x+t| + Hats.ramp a |x-t| ∧
    Hats.ramp a |x+t| + Hats.ramp a |x-t| ≤ 2*Hats.ramp a x + leak l u a w := by
  have h₀ : max (l-a) (a-u) ≤ |x-a| := by
    refine max_le ?_ ?_ <;>
      linarith only [hx.1,hx.2,le_abs_self (x-a),neg_le_abs (x-a)]
  have p := kink (z := x-a) (t := t)
    ((sub_le_sub ht h₀).trans (le_max_right _ _)) (le_max_left 0 _)
  have j : l+a ≤ |-x-a| := by linarith only [hx.1,neg_le_abs (-x-a)]
  have q := kink (z := -x-a) (t := t)
    ((sub_le_sub ht j).trans (le_max_right _ _)) (le_max_left 0 _)
  rw [max_eq_right (by linarith only [ha,h0] : -x-a ≤ 0)] at q
  rw [abs_ramp ha,abs_ramp ha,show x+t-a=x-a+t by ring,show x-t-a=x-a-t by ring,
    show -(x+t)-a=-x-a-t by ring,show -(x-t)-a=-x-a+t by ring]
  unfold Hats.ramp leak
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
