import N18.Majority.Main

/-!
# Consequences of a certified lower endpoint

All intervals use the same conversion from bias to Schmidt parameter.
In the event of a negative answer the separation witness can be chosen
at a parameter strictly below this endpoint.
-/
noncomputable section
namespace N18.Majority

structure Above (q : ℝ) : Prop where
  spin : ∀ {p : ℝ}, q ≤ p → p < 1 → OneBit p
  projective : ∀ {p : ℝ}, q ≤ p → p < 1 → Quantum.ProjectiveOneBit p
  remaining : Question ↔ ∀ p : ℝ, 1/2 < p → p < q → OneBit p
  witness : ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < q ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p

theorem Spans.above {l : ℕ} (h : Spans l 140000) {q : ℝ}
    (h₀ : 1/2 < q) (h₁ : q ≤ 1) (e : Harmonic.prob l = bias q) : Above q := by
  have spin : ∀ {p : ℝ}, q ≤ p → p < 1 → OneBit p := by
    intro p hp hq
    apply h.sufficient (h₀.trans_le hp) _ hq
    rw [e]
    unfold bias
    linarith
  have remaining : Question ↔ ∀ p : ℝ, 1/2 < p → p < q → OneBit p := by
    constructor
    · exact fun h p hp hq => h p hp (hq.trans_le h₁)
    intro a p hp hq
    rcases lt_or_ge p q with hl|hl
    · exact a p hp hl
    · exact spin hl hq
  refine ⟨spin,?_,remaining,?_⟩
  · intro p hp hq
    exact Quantum.all_projective (by linarith) hq.le (spin hp hq)
  · rw [remaining]
    simp only [oneBit_iff_bellBound,BellBound,not_forall,not_le,exists_prop]

end N18.Majority
