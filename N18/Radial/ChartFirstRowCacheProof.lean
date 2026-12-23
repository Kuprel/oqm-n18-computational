import N18.Radial.ChartFirstPooledComplete
import N18.Radial.ChartFirstRowCache

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable {r : Fin 13 → ℕ} {k n : ℕ}

theorem moveBook_ok {s : Fin 13 → ℕ} (e : r = s) (Z : Test r k) (P : Fast.Sheet (n+1)) :
    moveBook e Z P = Pooled.book Z P := by
  cases e
  rfl

theorem cachedBook_ok (Z : Test r k) (P : Fast.Sheet (n+1)) :
    cachedBook Z P = Pooled.book Z P := moveBook_ok _ Z P

theorem cached_ok (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Fast.Cache 13 Fast.Word) (M : Fast.Market) (S : Signed (fun i => r i+1) (k+1))
    (P : Fast.Sheet (n+1)) (extra : Bool) (depth q : ℕ) (γ : Fast.Word) (f : ℤ → Bool) :
    Pooled.cached D U dy M S P extra depth q γ f = Pooled.score D U dy M S P extra depth q γ f := by
  simp only [Pooled.cached,Pooled.score,cachedBook_ok,book_ok]

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
