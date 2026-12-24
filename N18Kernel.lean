import N18.Triple.Result
import N18.Radial.ChartClosedEnds

/-!
# The range that needs only Lean's kernel

For `0.59 ≤ p ≤ 1` the proof uses no `native_decide`, so it rests on Lean's kernel and the
three standard axioms alone.
-/
namespace N18

/-- One bit suffices for every `p` from 0.59 to 1, both ends included, without `native_decide`. -/
theorem one_bit_from_59_kernel {p : ℝ} (hp : 59/100 ≤ p) (hq : p ≤ 1) :
    Quantum.ProjectiveOneBit p := by
  rcases hq.lt_or_eq with h | h
  · exact fifty_nine_hundredths_projective hp h
  · exact closed_ends_projective (.inr h)

end N18

#print axioms N18.one_bit_from_59_kernel
