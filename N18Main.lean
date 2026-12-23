import N18.Radial.ChartLatitudeDescentGEnd

/-!
# One bit simulates every projective measurement for 0.5035 ≤ p ≤ 1

The state is `√p |00⟩ + √(1-p) |11⟩`. `Quantum.ProjectiveOneBit p` says that one
probability law for a shared seed, and one protocol in which Alice sends Bob a single
bit, give exactly the quantum probabilities of every pair of finite-outcome local
projective measurements. Its definition is in `N18/Projective.lean`.

Numerical steps below `p = 0.59` use `native_decide`, so they rely on the Lean compiler
as well as the kernel. `N18.three_fifths_projective` covers `3/5 ≤ p < 1` without it.
-/
namespace N18

/-- **Main theorem.** One bit suffices for every `p` from 0.5035 to 1, both ends included. -/
theorem one_bit_from_5035 {p : ℝ} (hp : 5035/10000 ≤ p) (hq : p ≤ 1) :
    Quantum.ProjectiveOneBit p :=
  Interpolation.LabelLaw.Ball.Chart.First.Inland.DescentGEnd.simulated
    (le_trans (by norm_num) hp) hq

/-- The same range for spin measurements. -/
theorem one_bit_spin_from_5035 {p : ℝ} (hp : 5035/10000 ≤ p) (hq : p ≤ 1) : OneBit p :=
  (Quantum.projective_iff (by linarith) hq).mp (one_bit_from_5035 hp hq)

/-- What is left of the catalogue question N18: only `1/2 < p < 0.5035`. -/
theorem question_iff_below_5035 :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 5035/10000 → OneBit p := by
  constructor
  · exact fun h p hp hq => h p hp (by linarith)
  intro h p hp hq
  rcases lt_or_ge p (5035/10000) with hl | hl
  · exact h p hp hl
  · exact one_bit_spin_from_5035 hl hq.le

/-- A negative answer would need a finite Bell score violated somewhere in that gap. -/
theorem not_question_iff_5035_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 5035/10000 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p := by
  rw [question_iff_below_5035]
  simp only [oneBit_iff_bellBound, BellBound, not_forall, not_le, exists_prop]

end N18
