import N18.Radial.ChartFirstRecombine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable {n : ℕ} (L : Layout) (X : Base.Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)
    (P : Fast.Sheet (n+1))

theorem sum_parts {α β : Type} [Fintype α] [AddCommMonoid β] (b : α → Bool) (f : α → β) :
    (∑ x, if b x then f x else 0) + (∑ x, if b x then 0 else f x) = ∑ x, f x := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

theorem combined (E : Set Table) :
    Step (Book.empty (n+1)) (Pooled.collect (Base.prepare L X γ extra depth) P)
      (∑ x : L.Cells, allH L X γ E x) (∑ x : L.Cells, allRevenue L X γ E x) := by
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  have a := walk_all (refined Z D P) (Book.empty (n+1))
    (fun x => if divided D x then allH L X γ E x else 0)
    (fun x => if divided D x then allRevenue L X γ E x else 0)
    (divided_step L X γ extra depth P E)
  have b := a.add (coarsened L X γ extra depth P E _)
  rw [sum_parts (divided D),sum_parts (divided D)] at b
  exact b

theorem charged {F : Field} (h : Base.Lower L (Base.read L X) F)
    (hi : Integrable (realize F) tableLaw) (E : Set Table) :
    Step (Book.empty (n+1)) (Pooled.collect (Base.prepare L X γ extra depth) P)
      (selected L E) (∫ x in E, net L F (rad γ) x ∂tableLaw) := by
  have e := combined L X γ extra depth P E
  simp only [allH,Base.sum_moments] at e
  exact e.mono (h.revenue hi E)

theorem score_eq {r : Fin 13 → ℕ} {k : ℕ}
    (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
    (M : Fast.Market) (S : Signed (fun i => r i+1) (k+1))
    (P : Fast.Sheet (n+1)) (extra : Bool) (depth q : ℕ) (γ : Fast.Word) (f : ℤ → Bool) :
    Pooled.score D U dy M S P extra depth q γ f =
      (Pooled.collect (r:=r) (c:=k) ⟨D,S,dy,γ,extra,depth⟩ P).verify U M q f := by
  simp only [Pooled.score,Book.verify,Book.due,dense_cost,predict_cost]

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
