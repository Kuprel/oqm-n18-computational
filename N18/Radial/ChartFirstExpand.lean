import N18.Radial.ChartFirstPredict
import N18.Radial.ChartFirstGroup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Fast Fast.Refine


variable {n : ℕ}

def inflate (P : Sheet n) : Sheet n :=
  ⟨P.data.map (· * 2097152),by rw [Array.size_map,P.size]⟩

theorem inflate_key (P : Sheet n) (k : Fin n) (i : Fast.Axis) :
    (inflate P).atKey k i = P.atKey k i * 2097152 := by
  simp only [inflate,Sheet.atKey,Array.getElem_map]

theorem inflate_price (P : Sheet n) (w : Weights) (k : Fin n) :
    w.price (inflate P) k = Predict.quote P w k := by
  have eq (x : ℤ) : Fast.up (x * 2097152) Word.unit = Fast.up x 1048576 := by
    unfold Fast.up Word.unit
    omega
  simp only [Weights.price,Weights.dot,inflate_key,Predict.quote]
  rw [←eq]
  simp only [fold6,add_mul,mul_assoc]

theorem predict_assign (P : Sheet (n+1)) (B : Book (n+1)) (w : Weights) (m : ℤ) :
    Predict.assign P B w m = B.add (inflate P) w m := by
  have eq : w.price (inflate P) = Predict.quote P w := funext (inflate_price P w)
  rw [Predict.assign,Book.add,eq]

theorem predict_settle (P : Sheet (n+1)) (W : Spacing) (q : Quad) (B : Book (n+1)) :
    Predict.settle P W q B = q.settle W q.signs (inflate P) B := by
  simp only [Predict.settle,Quad.settle,issue,predict_assign]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
