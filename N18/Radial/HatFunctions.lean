import N18.Radial.HeightLaw

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Hats

def ramp (l z : ℝ) := max (z-l) 0

def rise (l m z : ℝ) :=
  if l = m then 1-l else (ramp l z - ramp m z)/(m-l)

def hat (l m r z : ℝ) := rise l m z - rise m r z

structure Knots (l m r : ℝ) : Prop where
  left : 0 ≤ l
  mid : l ≤ m
  mid' : m ≤ r
  right : r ≤ 1
  leftEnd : l = m → l = 0
  rightEnd : m = r → m = 1

theorem rise_cont (l m : ℝ) : Continuous (rise l m) := by
  unfold rise ramp
  by_cases h : l=m
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    fun_prop

theorem hat_cont (l m r : ℝ) : Continuous (hat l m r) :=
  (rise_cont l m).sub (rise_cont m r)

theorem rise_range {l m : ℝ} (hl : 0 ≤ l) (hm : m ≤ 1) (h : l ≤ m) (z : ℝ) :
    0 ≤ rise l m z ∧ rise l m z ≤ 1 := by
  rcases h.eq_or_lt with e|e
  · rw [rise,if_pos e]
    constructor <;> linarith
  rw [rise,if_neg e.ne]
  have hp : 0 < m-l := sub_pos.mpr e
  constructor
  · exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) hp.le
  · rw [div_le_iff₀ hp]
    unfold ramp
    rcases le_total z m with ha|ha
    · rw [max_eq_right (sub_nonpos.mpr ha),sub_zero,one_mul]
      exact max_le (by linarith) hp.le
    · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr (h.trans ha))]
      linarith

theorem hat_range {l m r : ℝ} (hs : Knots l m r) (z : ℝ) :
    0 ≤ hat l m r z ∧ hat l m r z ≤ 1 := by
  have a := rise_range hs.left (hs.mid'.trans hs.right) hs.mid z
  have b := rise_range (hs.left.trans hs.mid) hs.right hs.mid' z
  unfold hat
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ b.1).trans a.2⟩
  rcases le_total z m with h|h
  · have hr : rise m r z = 0 := by
      unfold rise ramp
      split
      · exact sub_eq_zero.mpr (hs.rightEnd ‹_›).symm
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hs.mid')),
          sub_zero,zero_div]
    exact hr.le.trans a.1
  · have hl : rise l m z = 1 := by
      unfold rise ramp
      split
      · rw [hs.leftEnd ‹_›,sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr (hs.mid.trans h)),max_eq_left (sub_nonneg.mpr h),
          show z-l-(z-m)=m-l by ring,div_self (sub_ne_zero.mpr (Ne.symm ‹_›))]
    exact b.2.trans hl.ge

def height (R : Frame) := |zed R|

theorem height_cont : Continuous height := zed_cont.abs

theorem ramp_mean {l : ℝ} (h : 0 ≤ l) (h' : l ≤ 1) :
    (∫ R, ramp l (height R) ∂uniform) = (1-l)^2/2 := by
  rcases h'.eq_or_lt with e|e
  · have hz (R) : ramp l (height R) = 0 := max_eq_right
      (sub_nonpos.mpr ((zed_bound R).trans e.ge))
    simp_rw [hz]
    simp [e]
  exact tail_mean h e

theorem rise_mean {l m : ℝ} (hl : 0 ≤ l) (hm : m ≤ 1) (h : l ≤ m) :
    (∫ R, rise l m (height R) ∂uniform) = 1-(l+m)/2 := by
  unfold rise
  rcases h.eq_or_lt with e|e
  · simp only [if_pos e,integral_const,probReal_univ,one_smul]
    linarith
  have hi (t : ℝ) : Integrable (fun R => ramp t (height R)) uniform :=
    continuous_integrable ((height_cont.sub continuous_const).max continuous_const)
  simp only [if_neg e.ne]
  rw [integral_div,integral_sub (hi l) (hi m),ramp_mean hl (h.trans hm),
    ramp_mean (hl.trans h) hm,div_eq_iff (sub_ne_zero.mpr e.ne')]
  ring

theorem hat_mean {l m r : ℝ} (hs : Knots l m r) :
    (∫ R, hat l m r (height R) ∂uniform) = (r-l)/2 := by
  have hi (a b) : Integrable (fun R => rise a b (height R)) uniform :=
    continuous_integrable ((rise_cont _ _).comp height_cont)
  unfold hat
  rw [integral_sub (hi l m) (hi m r),rise_mean hs.left (hs.mid'.trans hs.right) hs.mid,
    rise_mean (hs.left.trans hs.mid) hs.right hs.mid']
  ring

end Hats

end
end N18.Interpolation.LabelLaw.Ball
