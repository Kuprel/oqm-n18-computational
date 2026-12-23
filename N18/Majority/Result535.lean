import N18.Majority.Conclusion
import N18.Majority.Range535

/-! # Exact one-bit simulation for 107/200 ≤ p < 1 -/
namespace N18

theorem Majority.above535 : Majority.Above (107/200) :=
  Majority.range535.above (by norm_num) (by norm_num) (by norm_num [Harmonic.prob,Harmonic.M,bias])

theorem one_hundred_seven_two_hundredths {p : ℝ} (hp : 107/200 ≤ p) (hq : p < 1) : OneBit p :=
  Majority.above535.spin hp hq

theorem one_hundred_seven_two_hundredths_projective {p : ℝ} (hp : 107/200 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Majority.above535.projective hp hq

theorem question_iff_below_one_hundred_seven_two_hundredths :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 107/200 → OneBit p :=
  Majority.above535.remaining

theorem not_question_iff_one_hundred_seven_two_hundredths_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 107/200 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p :=
  Majority.above535.witness

#print axioms one_hundred_seven_two_hundredths_projective
end N18
