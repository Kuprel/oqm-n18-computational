import N18.Radial.ChartInterval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Interval

def mul (X Y : Interval) : Interval :=
  let a := X.a * Y.a
  let b := X.a * Y.b
  let c := X.b * Y.a
  let d := X.b * Y.b
  ⟨down (min (min a b) (min c d)) unit,up (max (max a b) (max c d)) unit⟩

theorem vary {a b t x : ℝ} {Z : Interval} (ht : t ∈ Icc a b)
    (ha : Z.Holds (x*a)) (hb : Z.Holds (x*b)) : Z.Holds (x*t) := by
  rcases le_total 0 x with h|h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left ht.1 h),(mul_le_mul_of_nonneg_left ht.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left ht.2 h),(mul_le_mul_of_nonpos_left ht.1 h).trans ha.2⟩

theorem down_mono {x y : ℤ} (h : x ≤ y) : down x unit ≤ down y unit :=
  Int.ediv_le_ediv unit_pos h

theorem up_mono {x y : ℤ} (h : x ≤ y) : up x unit ≤ up y unit :=
  neg_le_neg (down_mono (neg_le_neg h))

theorem mul_corner {X Y : Interval} {a b : ℤ}
    (h : a = X.a ∨ a = X.b) (g : b = Y.a ∨ b = Y.b) :
    (X.mul Y).Holds (real a * real b) := by
  refine ⟨(real_le (down_mono ?_)).trans (product a b).1,
    (product a b).2.trans (real_le (up_mono ?_))⟩
  all_goals rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp

theorem Holds.mul {X Y : Interval} {x y : ℝ} (h : X.Holds x) (g : Y.Holds y) :
    (X.mul Y).Holds (x*y) := by
  rw [mul_comm]
  apply vary h
  · rw [mul_comm]
    exact vary g (mul_corner (.inl rfl) (.inl rfl)) (mul_corner (.inl rfl) (.inr rfl))
  · rw [mul_comm]
    exact vary g (mul_corner (.inr rfl) (.inl rfl)) (mul_corner (.inr rfl) (.inr rfl))

end Chart.Fixed.Interval
end
end N18.Interpolation.LabelLaw.Ball
