import N18.Harmonic.Checklist
import N18.Triple.Result

/-!
# Kernel proof of sufficiency for the entire range

For an arbitrary suite of data, acceptance by a single Boolean test
implies exact projective simulation for every 57/100 ≤ p < 1. This
file imports none of the numerical proofs using native evaluation.
-/
namespace N18.Harmonic

variable {s : Suite} {p : ℝ}

theorem spin_of_check (h : s.check = true) (hp : 57/100 ≤ p) (hq : p < 1) : OneBit p := by
  rcases le_total p (59/100) with hl|hl
  · exact covers_range (Suite.covers h) hp hl
  · exact fifty_nine_hundredths hl hq

theorem projective_of_check (h : s.check = true) (hp : 57/100 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) hq.le (spin_of_check h hp hq)

#print axioms spin_of_check
#print axioms projective_of_check
end N18.Harmonic
