import N18.Radial.ChartMidScaleBook

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Book

variable {n m k : ℕ}

def doubled (X : Block n k) : Rect n k :=
  fun i j => (X i j:ℝ)/(priceUnit:ℝ)^2

theorem move_eq {F : Split n k m} {U : Block n k} {D : Block n m}
    (hu : F.U = shellReal U) (hd : F.D = shellReal D)
    (a : ℤ) (Y : Block m (k+1)) :
    doubled (Mat.read (Aggregate.move a U D Y)) = F.response (price a) (shellReal Y) := by
  funext i j
  have w : ((firstRow (0:ℤ) (fun h => a * U i h) j:ℤ):ℝ)/(priceUnit:ℝ)^2 =
      head 0 (fun h => price a * shellReal U i h) j := by
    cases j using Fin.cases <;> simp [head,price,shellReal,div_mul_div_comm,sq]
  simp only [doubled,Aggregate.move,Mat.read_save,Int.cast_add,add_div,w,Split.response,hu,hd]
  simp only [Moment.product,sumI_eq,Int.cast_sum,Int.cast_mul,shellReal,price,
    div_mul_div_comm,sq,Finset.sum_div]

theorem norm_pos : (0:ℝ) < normDen := by
  rw [normDen,Int.cast_mul]
  exact mul_pos (by norm_num [zden]) outer_pos

theorem sq_scale (x y : ℤ) :
    price x*price y/2*normDen = ((x*y*squareDen:ℤ):ℝ) := by
  norm_num [price,priceUnit,squareDen,normDen,zden,Ledger.outerDen,Ledger.den,unit,priceDen]
  ring

theorem linear_scale (x y : ℤ) :
    ((x:ℝ)/(priceUnit:ℝ)^2)*price y*normDen = ((x*y*shiftDen:ℤ):ℝ) := by
  norm_num [price,priceUnit,shiftDen,normDen,zden,Ledger.outerDen,Ledger.den,unit,priceDen]
  ring

theorem fee_eq (Y : Block m (k+1)) (X : Block n (k+1)) (b : Fin n → ℤ) (i j : Fin (k+1)) :
    (Quad.fee (shellReal Y) (doubled X) (fun h => price (b h))).packed i j * normDen =
      (fee Y X b i j:ℝ) := by
  simp only [Quad.packed,Quad.fee,fee,add_mul,ite_mul,zero_mul,ite_self,add_zero,shellReal,
    Moment.pull,doubled,Finset.sum_div,Finset.sum_mul,sq_scale,neg_mul,linear_scale,
    Int.cast_sub,Int.cast_ite,Int.cast_zero,sumI_eq,Int.cast_sum]
  split <;> ring

end Book

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
