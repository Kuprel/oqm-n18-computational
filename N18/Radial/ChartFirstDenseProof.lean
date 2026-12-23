import N18.Radial.ChartFirstDense
import N18.Radial.ChartFirstEagerCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Fast Fast.Refine


variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem dense_quote (P : Sheet n) (w : Weights) :
    Dense.quote P w = Predict.quote P w := rfl

theorem dense_price (P : Sheet n) (w : Weights) :
    Dense.price P w = w.price P := rfl

theorem dense_bracket (cost : Fin n → ℤ) (m w : ℤ) (fuel : ℕ) (i j : Fin n) :
    Dense.bracket cost m w fuel i j (cost i) (cost j) =
      let p := Fast.search cost m fuel i j
      Dense.split p.1 p.2 (cost p.1) (cost p.2) m w := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ f ih =>
    simp only [Dense.bracket,Fast.search]
    split
    · rfl
    · split <;> apply ih

theorem dense_choose (cost : Fin (n+1) → ℤ) (m w : ℤ) :
    Dense.choose cost m w = Fast.choose cost m w := by
  simp only [Dense.choose,Fast.choose,dense_bracket]
  rfl

theorem dense_scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) (m : ℤ) :
    Dense.scatter P k j v m = P.scatter k j (fun s => prodUp m (v s)) Fast.order := rfl

theorem dense_deposit (P : Sheet n) (k : Fin n) (w : Weights) (m : ℤ) :
    Dense.deposit P k w m = P.deposit k w m := by
  simp only [Dense.deposit,Sheet.deposit,dense_scatter]

theorem dense_push (B : Book n) (w : Weights) (s : Piece n) (m : ℤ) :
    Dense.push B w s m = B.push w s m := by
  simp only [Dense.push,Book.push,Sheet.update,dense_deposit]

theorem dense_assign (P : Sheet (n+1)) (B : Book (n+1)) (w : Weights) (m : ℤ) :
    Dense.assign P B w m = Predict.assign P B w m := by
  simp only [Dense.assign,Predict.assign,dense_push,dense_choose,dense_quote]

theorem dense_settle (P : Sheet (n+1)) (W : Spacing) (q : Quad) (B : Book (n+1)) :
    Dense.settle P W q B = Predict.settle P W q B := by
  simp only [Dense.settle,Predict.settle,dense_assign]

theorem dense_cost (V : Sheet n) (a : Charge n) :
    Dense.cost V a = Predict.cost V a := by
  simp only [Dense.cost,Predict.cost,dense_price]

theorem dense_process (extra : Bool) (P : Sheet (n+1)) (depth : ℕ) :
    Dense.process extra P depth = Eager.process extra P depth := by
  induction depth with
  | zero => funext W q B; exact dense_settle P W q B
  | succ d ih =>
    funext W q B
    simp only [Dense.process,Eager.process,ih,dense_settle]
    cases q.cut extra <;> rfl

theorem dense_collect (Z : Fast.Refine.Test r k) (P : Sheet (n+1)) :
    Dense.collect Z P = Eager.collect Z P := by
  simp only [Dense.collect,Eager.collect,dense_process]

theorem dense_score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ) (γ : Word) (f : ℤ → Bool) :
    Dense.score D U dy I J M c t P extra depth q γ f =
      Eager.score D U dy I J M c t P extra depth q γ f := by
  simp only [Dense.score,Eager.score,dense_collect,dense_cost]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
