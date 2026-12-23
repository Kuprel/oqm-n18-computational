import N18.Radial.MeshNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Hats
variable {l m r z : ℝ}

theorem rising_start (hm : l ≠ m ∨ l = 1) (h : z ≤ l) (hle : l ≤ m) :
    rise l m z = 0 := by
  unfold rise ramp
  split
  · next e => rw [hm.resolve_left (not_not.mpr e),sub_self]
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hle)),
      sub_zero,zero_div]

theorem rising_end (hm : l ≠ m ∨ l = 0) (h : m ≤ z) (hle : l ≤ m) :
    rise l m z = 1 := by
  unfold rise ramp
  split
  · next e => rw [hm.resolve_left (not_not.mpr e),sub_zero]
  · next e =>
      rw [max_eq_left (sub_nonneg.mpr (hle.trans h)),max_eq_left (sub_nonneg.mpr h),
        show z-l-(z-m)=m-l by ring,div_self (sub_ne_zero.mpr (Ne.symm e))]

theorem rising_inside (hm : l < m) (h : z ∈ Icc l m) : rise l m z = (z-l)/(m-l) := by
  rw [rise,if_neg hm.ne,ramp,ramp,max_eq_left (sub_nonneg.mpr h.1),
    max_eq_right (sub_nonpos.mpr h.2),sub_zero]

theorem start_eq (h : Knots l m r) (hz : z ≤ m) : rise m r z = 0 := by
  exact rising_start (or_iff_not_imp_left.mpr fun e => h.rightEnd (not_not.mp e)) hz h.mid'

theorem end_eq (h : Knots l m r) (hz : m ≤ z) : rise l m z = 1 := by
  exact rising_end (or_iff_not_imp_left.mpr fun e => h.leftEnd (not_not.mp e)) hz h.mid

theorem hat_zero (h : Knots l m r) (hz : (z ≤ l ∧ l < m) ∨ (r ≤ z ∧ m < r)) :
    hat l m r z = 0 := by
  rcases hz with ⟨u,v⟩|⟨u,v⟩
  · rw [hat,start_eq h (u.trans h.mid),rising_start (.inl v.ne) u h.mid,sub_zero]
  · rw [hat,end_eq h (h.mid'.trans u),rising_end (.inl v.ne) u h.mid',sub_self]

theorem hat_up (h : Knots l m r) (hm : l < m) (hz : z ∈ Icc l m) :
    hat l m r z = (z-l)/(m-l) := by
  rw [hat,start_eq h hz.2,rising_inside hm hz,sub_zero]

theorem hat_down (h : Knots l m r) (hm : m < r) (hz : z ∈ Icc m r) :
    hat l m r z = 1-(z-m)/(r-m) := by
  rw [hat,end_eq h hz.1,rising_inside hm hz]
end Hats
end
end N18.Interpolation.LabelLaw.Ball
