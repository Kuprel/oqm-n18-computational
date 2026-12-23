import N18.Radial.ChartTinyTariff

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur


namespace Tariff
variable {a h d u t z L P B R : ℝ}

/-- A northern strip. The slope of the price between the two possible
kinks is the smaller of its slope above both kinks and its coefficient
on the height below both kinks. -/
def face (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 0 ≤ d) (hu : 0 ≤ u) : Tariff :=
  ⟨0,h,a,min h a,d,u,le_rfl,le_min hh ha,min_le_right _ _,hd,hu⟩

section Face
variable (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 0 ≤ d) (hu : 0 ≤ u)

theorem face_le (e : h = 2*a-R) (x : ℝ) (ht : t ∈ Icc d u) :
    (face ha hh hd hu).value x ≤ net a R t x := by
  let k := min h a
  have f : max 0 (x-d) ≤ max 0 (x-t)+(t-d) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr ht.1)
    linarith only [le_max_right 0 (x-t)]
  have g := max_le_max_left (0:ℝ) (sub_le_sub_left ht.2 x)
  change 0*x + h*d + k*max 0 (x-d) + (a-k)*max 0 (x-u) ≤ _
  rw [net,← e]
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ k from le_min hh ha),
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (show k ≤ a from min_le_right _ _)),
    mul_nonneg (sub_nonneg.mpr (show k ≤ h from min_le_left _ _)) (sub_nonneg.mpr ht.1)]

theorem face_flat (hL : 0 < L) :
    (face ha hh hd hu).Lower L (2*h*d/L) := by
  intro n hn
  simpa only [face,total,zero_add] using (profile_flat (e := 0) (u := u)
    (le_min hh ha) hh (min_le_right _ _) hd hn.1 hn.2 hL)

theorem face_light (l : a ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 1) (htd : t*L ≤ d) :
    (face ha hh hd hu).Lower L (2*h*t + a*(1-t)^2) := by
  intro n hn
  have v := (mul_le_mul_of_nonneg_left hn.2 ht).trans htd
  have w : a*(1-t) ≤ h := (mul_le_of_le_one_right ha (sub_le_self _ ht)).trans l
  simpa only [face,total,min_eq_right l,zero_add] using
    (profile_light (e := 0) (u := u) ha hn.1 ht' v w)

theorem face_heavy (l : h ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) (htd : t*L ≤ d) :
    (face ha hh hd hu).Lower L (h + h*t^2) := by
  intro n hn
  have v := (mul_le_mul_of_nonneg_left hn.2 ht).trans htd
  simpa only [face,total,min_eq_left l,zero_add] using
    (profile_heavy (e := 0) (u := u) hh l hn.1 ht ht' v)

theorem face_both (l : h < a) (ht : 0 ≤ t) (ht' : t ≤ 1) (htd : t*u ≤ d)
    (hb : 0 ≤ B) (hb' : B ≤ h*t^2) (L : ℝ) :
    (face ha hh hd hu).Lower L (h + (a-h)*B/(a-h+B)) := by
  intro n hn
  simpa only [face,total,min_eq_left l.le,zero_add] using
    (profile_both (e := 0) hh l hn.1 hu ht ht' htd hb hb')

end Face

/-- A secondary label after moving the radial origin past any free
interval. The remaining shift d is nonnegative. -/
def back (ha : 0 ≤ a) (hd : 0 ≤ d) : Tariff :=
  ⟨0,2*a,a,a,d,d,le_rfl,ha,le_rfl,hd,hd⟩

theorem back_value (ha : 0 ≤ a) (hd : 0 ≤ d) (x : ℝ) :
    (back ha hd).value x = a*max (2*d) (x+d) := by
  simp only [back,value,profile,zero_mul,zero_add,sub_self,add_zero]
  simpa only [add_sub_cancel_right] using other_eq a d (x+d)

theorem back_dual (ha : 0 < a) (hd : 0 ≤ d) (hz : 0 ≤ z) (hp : P ≤ R)
    (hat : 2*a*d < R → 1/a - 2*d/R ≤ z) (L : ℝ) : (back ha.le hd).Dual L P z := by
  intro n hn
  simpa only [back,total,profileCost,zero_mul,zero_add,sub_self,add_zero] using
    other_capped ha hd hn.1 hz hp hat

theorem back_scaled {c : ℝ} (hc : 0 < c) (ha : 0 < a) (hd : 0 ≤ d)
    (hz : 0 ≤ z) (hp : P ≤ c*R) (hat : 2*a*d < R → 1/a - 2*d/R ≤ z) (L : ℝ) :
    (back ha.le (mul_nonneg hc.le hd)).Dual L P z := by
  refine back_dual ha (mul_nonneg hc.le hd) hz hp ?_ L
  intro ht
  have b : 2*a*d < R := (mul_lt_mul_iff_right₀ hc).mp (by linarith only [ht])
  rw [show 2*(c*d) = c*(2*d) by ring,mul_div_mul_left _ _ hc.ne']
  exact hat b

end Tariff

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
