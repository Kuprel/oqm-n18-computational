import N18.TwoThirds
import N18.Maximal

namespace N18
open Set

/-- The Bell inequalities make the exact one-bit property closed.
Every inequality only contains finitely many continuous Born probabilities. -/
theorem oneBit_closure {D : Set ℝ} (h : ∀ x ∈ D, OneBit x)
    {p : ℝ} (hp : p ∈ closure D) : OneBit p := by
  apply of_bellBound
  intro ι _ t w L hv
  let f := fun x : ℝ => ∑ i, w i * (t i).target x
  have hc : Continuous f := by
    unfold f Trial.target born correlation
    fun_prop
  have s : D ⊆ {x | f x ≤ L} := fun x hx => (h x hx).bellBound ι t w L hv
  exact closure_minimal s (isClosed_le hc continuous_const) hp

theorem product_one_bit : OneBit 1 := by
  refine oneBit_closure (D := Ico (2/3:ℝ) 1) (fun _ h => two_thirds h.1 h.2) ?_
  rw [closure_Ico (by norm_num : (2/3:ℝ) ≠ 1)]
  norm_num

theorem product_projective : Quantum.ProjectiveOneBit 1 :=
  Quantum.all_projective (by norm_num) le_rfl product_one_bit

theorem closed_ends_projective {p : ℝ} (e : p = 1/2 ∨ p = 1) :
    Quantum.ProjectiveOneBit p := by
  rcases e with rfl|rfl
  · exact maximally_entangled_projective
  · exact product_projective

end N18
