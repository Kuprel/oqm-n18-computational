import N18.Radial.ChartVertex693

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable (s l q : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)

def ForBiases (cs : List ℕ) :=
  ∀ c ∈ cs, ForTilts s l q c top G B (B.t₀ :: B.ts)

theorem ForBiases.empty : ForBiases s l q top G B [] := by
  intro c hc
  cases hc

theorem ForBiases.cons {c : ℕ} {cs : List ℕ}
    (head : ForTilts s l q c top G B (B.t₀ :: B.ts)) (tail : ForBiases s l q top G B cs) :
    ForBiases s l q top G B (c::cs) := by
  intro b hb
  rcases List.mem_cons.mp hb with e|e
  · exact e.symm ▸ head
  · exact tail b e

def Complete :=
  G.within B = true ∧ ∃ s : ℕ, 0 < s ∧ ForBiases s l q top G B (B.c₀ :: B.cs)

theorem complete (h : G.within B = true) (hs : 0 < s)
    (f : ForBiases s l q top G B (B.c₀ :: B.cs)) :
    Complete l q top G B := ⟨h,s,hs,f⟩

theorem fullyUpper (p : Series.Plan) (h : ∀ B ∈ p.leaves, Complete l q true G B) :
    G.Upper p l q := by
  intro B hB
  obtain ⟨v,s,hs,t⟩ := h _ hB
  exact ⟨v,s,hs,t⟩

theorem fullyLower (p : Series.Plan) (h : ∀ B ∈ p.leaves, Complete 0 q false G B) :
    G.Lower p q := by
  intro B hB
  obtain ⟨v,s,hs,t⟩ := h _ hB
  exact ⟨v,s,hs,t⟩

end N18.Radial.Fast
