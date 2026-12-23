import N18.Radial.ChartMidOffer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


/-- Binary choices for a lower support of each positive part. The two
outcomes of Alice's measurement may choose independently. -/
structure Branch where
  straight : Bool
  positive : Bool
  take : Bool → Bool

namespace Branch
variable (D : Branch) (w : Site)

def term (a : Bool) (x y : ℝ) :=
  if D.take a then N18.sign D.positive * w.offer D.straight a x y else 0

def level (x y : ℝ) := D.term w true x y + D.term w false x y

theorem term_le (a : Bool) (x y : ℝ) :
    D.term w a x y ≤ max 0 (N18.sign D.positive * w.offer D.straight a x y) := by
  unfold term
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem level_le (x y : ℝ) :
    D.level w x y ≤ w.cost D.straight D.positive x y :=
  add_le_add (D.term_le w true x y) (D.term_le w false x y)

theorem term_spec (a : Bool) : BiSpec 80 (D.term w a) := by
  unfold term
  by_cases h : D.take a = true
  · simp only [h,if_true]
    exact (w.offer_spec _ _).times _
  · simp only [if_neg h]
    exact BiSpec.const _

theorem spec : BiSpec 80 (D.level w) :=
  (D.term_spec w true).sum (D.term_spec w false)

variable {w}
theorem term_bound (h : w.Valid) (a : Bool) (x y : ℝ) :
    |D.term w a x y| ≤ 8 := by
  unfold term
  split
  · rw [abs_mul,show |N18.sign D.positive| = 1 by cases D.positive <;> norm_num [N18.sign],
      one_mul]
    exact Site.offer_bound h _ _ _ _
  · norm_num

theorem bound (h : w.Valid) (x y : ℝ) : |D.level w x y| ≤ 16 :=
  (abs_add_le _ _).trans ((add_le_add (D.term_bound h true x y)
    (D.term_bound h false x y)).trans (by norm_num))

end Branch

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
