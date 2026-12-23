import N18.Radial.ChartFirstCompact
import N18.Radial.ChartFirstEager

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Fast Fast.Refine


variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem eager_midpoint (p q : Spot) : Eager.midpoint p q = p.midpoint q := rfl

theorem eager_midline (q : Quad) (a : Bool) : Eager.midline q a = q.midline a := rfl

theorem eager_process (extra : Bool) (P : Sheet (n+1)) (depth : ℕ) :
    Eager.process extra P depth = Predict.process extra P depth := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    funext W q B
    simp only [Eager.process,Predict.process,ih,eager_midline]
    cases q.cut extra <;> rfl

theorem eager_collect (Z : Fast.Refine.Test r k) (P : Sheet (n+1)) :
    Eager.collect Z P = Predict.collect Z P := by
  simp only [Eager.collect,Predict.collect,eager_process]

theorem eager_score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ) (γ : Word) (f : ℤ → Bool) :
    Eager.score D U dy I J M c t P extra depth q γ f =
      Predict.score D U dy I J M c t P extra depth q γ f := by
  simp only [Eager.score,Predict.score,eager_collect]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
