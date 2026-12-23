import N18.Radial.ChartBlock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real

inductive Plan
  | cell (zone : Block)
  | tilt (k : ℕ) (u v : Plan)
  | bias (k : ℕ) (u v : Plan)

namespace Plan

def leaves : Plan → List Block
  | .cell B => [B]
  | .tilt _ u v | .bias _ u v => u.leaves ++ v.leaves

def valid : Plan → ℕ → ℕ → ℕ → ℕ → Bool
  | .cell B,i,j,a,b => B.valid && decide (B.t₀=i ∧ B.t₁=j ∧ B.c₀=a ∧ B.c₁=b)
  | .tilt k u v,i,j,a,b => u.valid i k a b && v.valid k j a b
  | .bias k u v,i,j,a,b => u.valid i j a k && v.valid i j k b

theorem select {P : Plan} {i j a b : ℕ} (h : P.valid i j a b = true)
    {c t : ℝ} (ht : t ∈ Icc (rad i) (rad j)) (hc : c ∈ Icc (rad a) (rad b))
    (hs : t < rad j ∨ j = 1000000) : ∃ B ∈ P.leaves, B.valid = true ∧ B.owns c t := by
  induction P generalizing i j a b with
  | cell B =>
    rw [valid,Bool.and_eq_true] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true h.2
    exact ⟨B,List.mem_cons_self,h.1,ht,hc,hs⟩
  | tilt k u v h₁ h₂ =>
    rw [valid,Bool.and_eq_true] at h
    rw [leaves]
    rcases lt_or_ge t (rad k) with e|e
    · obtain ⟨B,hB,z⟩ := h₁ h.1 ⟨ht.1,e.le⟩ hc (.inl e)
      exact ⟨B,List.mem_append_left _ hB,z⟩
    · obtain ⟨B,hB,z⟩ := h₂ h.2 ⟨e,ht.2⟩ hc hs
      exact ⟨B,List.mem_append_right _ hB,z⟩
  | bias k u v h₁ h₂ =>
    rw [valid,Bool.and_eq_true] at h
    rw [leaves]
    rcases le_total c (rad k) with e|e
    · obtain ⟨B,hB,z⟩ := h₁ h.1 ht ⟨hc.1,e⟩ hs
      exact ⟨B,List.mem_append_left _ hB,z⟩
    · obtain ⟨B,hB,z⟩ := h₂ h.2 ht ⟨e,hc.2⟩ hs
      exact ⟨B,List.mem_append_right _ hB,z⟩

end Plan
end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball
