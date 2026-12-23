import N18.Radial.ChartFirstRuleParts

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Rules
open Pool


variable {n : ℕ} {pay : ByRule.Rule n} {r : Fin 13 → ℕ} {k : ℕ}

theorem shifted_ok {s : Fin 13 → ℕ} (e : r = s) (Z : Test r k) :
    ByRule.shifted e Z pay = ByRule.raw Z pay := by
  cases e
  rfl

theorem collect_ok (Z : Test r k) :
    ByRule.collect Z pay = ByRule.raw Z pay := shifted_ok _ Z

theorem score_ok (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Fast.Cache 13 Fast.Word) (M : Fast.Market) (S : Signed (fun i => r i+1) (k+1))
    (extra : Bool) (depth q : ℕ) (γ : Fast.Word) (f : ℤ → Bool) :
    ByRule.score D U dy M S pay extra depth q γ f =
      (ByRule.collect (r:=r) (k:=k) ⟨D,S,dy,γ,extra,depth⟩ pay).verify U M q f := by
  simp only [ByRule.score,Book.verify,Book.due,dense_cost,predict_cost]

open Fast.Refine.Pooled

variable (L : Layout) (X : Base.Data L) (γ : ℕ) (extra : Bool) (depth : ℕ) (hp : Pays pay)
include hp

theorem combined (E : Set Table) :
    Step (Book.empty n) (ByRule.collect (Base.prepare L X γ extra depth) pay)
      (∑ x : L.Cells, allH L X γ E x) (∑ x : L.Cells, allRevenue L X γ E x) := by
  rw [Rules.collect_ok,ByRule.raw,Pool.layout_ok]
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  have a := walk_all (ByRule.refined Z D pay) (Book.empty n)
    (fun x => if divided D x then allH L X γ E x else 0)
    (fun x => if divided D x then allRevenue L X γ E x else 0)
    (Rules.divided_step L X γ extra depth hp E)
  have b := a.add (Rules.coarsened L X γ extra depth hp E _)
  rw [sum_parts (divided D),sum_parts (divided D)] at b
  exact b

theorem charged {F : Field} (h : Base.Lower L (Base.read L X) F)
    (hi : Integrable (realize F) tableLaw) (E : Set Table) :
    Step (Book.empty n) (ByRule.collect (Base.prepare L X γ extra depth) pay)
      (selected L E) (∫ x in E, net L F (rad γ) x ∂tableLaw) := by
  have e := Rules.combined L X γ extra depth hp E
  simp only [allH,Base.sum_moments] at e
  exact e.mono (h.revenue hi E)

end Rules

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
