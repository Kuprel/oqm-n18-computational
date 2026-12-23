import N18.Radial.ChartFirstInlandArea

namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Area
open Mesh

theorem within {a b i j x y m n : ℕ} (old : Done a b i j)
    (bounds : a ≤ x ∧ y ≤ b ∧ i ≤ m ∧ n ≤ j ∧ b ≤ 1000000) :
    Done x y m n := by
  intro p t E hp h ht hy hu he
  have mono {i j : ℕ} (hij : i ≤ j) : rad i ≤ rad j := by
    unfold rad
    gcongr
  refine old hp h ht ⟨⟨(mono bounds.1).trans hy.1.1,hy.1.2.trans (mono bounds.2.1)⟩,?_⟩
    ⟨(mono bounds.2.2.1).trans hu.1,hu.2.trans (mono bounds.2.2.2.1)⟩ he
  rcases hy.2 with g|g
  · exact Or.inl (g.trans_le (mono bounds.2.1))
  exact Or.inr (le_antisymm bounds.2.2.2.2 (g ▸ bounds.2.1))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Area
