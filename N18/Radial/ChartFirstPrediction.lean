import N18.Radial.ChartFirstExpand

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Fast Fast.Refine


variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem predict_process (extra : Bool) (P : Sheet (n+1)) (depth : ℕ) :
    Predict.process extra P depth = Quad.process extra (inflate P) depth := by
  induction depth with
  | zero =>
    funext W q B
    rw [Predict.process,Quad.process,predict_settle]
  | succ d ih =>
    funext W q B
    simp only [Predict.process,Quad.process,ih,predict_settle]
    cases q.cut extra <;> rfl

theorem predict_collect (Z : Fast.Refine.Test r k) (P : Sheet (n+1)) :
    Predict.collect Z P = Z.collect (inflate P) := by
  simp only [Predict.collect,Fast.Refine.Test.collect,predict_process]
  rfl

theorem predict_cost (V : Sheet n) : Predict.cost V = Book.cost V := by
  funext a
  simp only [Predict.cost,Book.cost,Weights.numerator,beq_iff_eq]
  split_ifs with h i i <;> simp_all

theorem predict_score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ) (γ : Word) (f : ℤ → Bool) :
    Predict.score D U dy I J M c t P extra depth q γ f =
      scoreAt D U dy I J M c t (inflate P) extra depth q γ f := by
  simp only [Predict.score,scoreAt,Fast.Refine.score,predict_collect,predict_cost,
    Book.verify,Book.due]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
