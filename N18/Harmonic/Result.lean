import N18.Harmonic.Block0
import N18.Harmonic.Block1
import N18.Harmonic.Block2
import N18.Harmonic.Block3
import N18.Harmonic.Block4
import N18.Harmonic.Block5
import N18.Harmonic.Conditional

/-!
# Exact one-bit simulation for 57/100 ≤ p < 1

The six certificates cover 0.14 ≤ 2p − 1 ≤ 0.18. Their finite
computations use Lean's `native_decide`, which trusts the compiler.
The proof from the checks to the simulation is kernel-checked.
-/
namespace N18
namespace Harmonic

def data : Suite := ⟨data0,data1,data2,data3,data4,data5⟩

theorem accepted : data.check = true := by
  unfold Suite.check
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨block0,block1⟩,block2⟩,block3⟩,block4⟩,block5⟩

end Harmonic

theorem fifty_seven_hundredths {p : ℝ} (hp : 57/100 ≤ p) (hq : p < 1) : OneBit p :=
  Harmonic.spin_of_check Harmonic.accepted hp hq

/-- One shared law for every pair of local finite-outcome projective
measurements at a fixed Schmidt parameter in this range. -/
theorem fifty_seven_hundredths_projective {p : ℝ} (hp : 57/100 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Harmonic.projective_of_check Harmonic.accepted hp hq

theorem question_iff_below_fifty_seven_hundredths :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 57/100 → OneBit p := by
  constructor
  · exact fun h p hp hq => h p hp (by linarith)
  intro h p hp hq
  rcases lt_or_ge p (57/100) with hl | hl
  · exact h p hp hl
  · exact fifty_seven_hundredths hl hq

theorem not_question_iff_fifty_seven_hundredths_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 57/100 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p := by
  rw [question_iff_below_fifty_seven_hundredths]
  simp only [oneBit_iff_bellBound, BellBound, not_forall, not_le, exists_prop]

#print axioms fifty_seven_hundredths_projective
end N18
