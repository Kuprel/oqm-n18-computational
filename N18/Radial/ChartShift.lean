import N18.Radial.ChartKnots

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Real

theorem captures.dist {n d : ℤ} {x : ℝ} (h : captures n d x) :
    |x - (val n:ℝ)| ≤ (d:ℝ)/scale := by
  unfold val
  push_cast
  rw [abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ scale_pos,sub_mul,div_mul_cancel₀ _ scale_pos.ne']
    linarith only [h.1]
  · rw [le_div_iff₀ scale_pos,sub_mul,div_mul_cancel₀ _ scale_pos.ne']
    linarith only [h.2]

def round (x : ℚ) : ℤ := ⌊x*scale⌋

theorem rounding (x : ℚ) :
    (round x:ℝ) ≤ (x:ℝ)*scale ∧ (x:ℝ)*scale ≤ (round x:ℝ)+1 := by
  have lo := Int.floor_le (x*(scale:ℚ))
  have hi := (Int.lt_floor_add_one (x*(scale:ℚ))).le
  unfold round
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem shifted {s t : ℝ} {y : ℚ} (hs : |s-t| ≤ (4:ℝ)/scale)
    (ht : |t-(y:ℝ)| ≤ (tolerance:ℝ)) : captures (round y) 6 s := by
  have m := (abs_sub_le s t (y:ℝ)).trans (add_le_add hs ht)
  have e := mul_le_mul_of_nonneg_right m scale_pos.le
  have b : |(s-(y:ℝ))*scale| ≤ ((4:ℝ)/scale+(tolerance:ℝ))*scale := by
    rw [abs_mul,abs_of_pos scale_pos]
    exact e
  have f : ((4:ℝ)/scale+(tolerance:ℝ)) * scale ≤ 5 := by
    norm_num [scale,tolerance]
  have d := abs_le.mp (b.trans f)
  rw [sub_mul] at d
  obtain ⟨lo,hi⟩ := rounding y
  unfold captures
  push_cast
  constructor <;> linarith only [d.1,d.2,lo,hi]

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball
