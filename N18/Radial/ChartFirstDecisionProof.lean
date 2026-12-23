import N18.Radial.ChartFirstPooled
import N18.Radial.ChartFirstDecisions

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable {r : Fin 13 → ℕ} {k n : ℕ}

theorem decisions_ok (Z : Test r k) (i : Fin 13) (j : Fin (r i)) (l : Fin k) :
    decisions Z i j l = Fast.save4 fun g => ((Z.quad (g,⟨i,j⟩,l)).cut Z.extra).isSome := by
  simp only [decisions,Quad.cut,Quad.scores,Quad.corner,Test.quad,Fast.save4_ok]
  rfl

theorem layout_ok (Z : Test r k) : Pooled.layout Z = Pooled.pattern Z := by
  have e (i : Fin 13) (j : Fin (r i)) := funext (decisions_ok Z i j)
  simp only [Pooled.layout,Pooled.pattern,e]

theorem book_ok (Z : Test r k) (P : Fast.Sheet (n+1)) :
    Pooled.book Z P = Pooled.collect Z P := by
  simp only [Pooled.book,Pooled.collect,layout_ok]

theorem check_ok (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Fast.Cache 13 Fast.Word) (M : Fast.Market) (S : Signed (fun i => r i+1) (k+1))
    (P : Fast.Sheet (n+1)) (extra : Bool) (depth q : ℕ) (γ : Fast.Word) (f : ℤ → Bool) :
    Pooled.check D U dy M S P extra depth q γ f = Pooled.score D U dy M S P extra depth q γ f := by
  simp only [Pooled.check,Pooled.score,book_ok]

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
