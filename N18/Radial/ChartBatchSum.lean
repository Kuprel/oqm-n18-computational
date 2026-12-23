import N18.Radial.ChartBatchArray

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


def sumTo (n : ℕ) (f : Fin n → ℤ) := Fin.foldl n (fun a i => a + f i) 0

theorem sumTo_eq (n : ℕ) (f : Fin n → ℤ) : sumTo n f = ∑ i, f i :=
  (finSum (fun a i => a + f i) 0 id f (fun _ _ => rfl)).trans (zero_add _)

def axisSum (f : Axis → ℤ) := sumTo 22 fun j => slots fun s => f (j,s)

theorem axisSum_eq (f : Axis → ℤ) : axisSum f = ∑ i, f i := by
  rw [axisSum,sumTo_eq]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [slots_eq]

variable {n : ℕ}

def accumulate (D : Ledger n) (b : Bool) :=
  Ledger.tabulate (n:=n) fun k a =>
    sumTo n fun j =>
      if j < k ∨ (j = k ∧ b = true) then D.atKey j a else 0

theorem accumulate_eq (D : Ledger n) (b : Bool) :
    (accumulate D b).atKey = cumulative D.atKey b := by
  funext k a
  simp only [accumulate,Ledger.tabulate_eq,sumTo_eq,cumulative]

def filterTotal (A : ArrayK) (z u : Axis → ℤ) (i : Axis) :=
  min (up (axisSum fun j => capped A i j*u j) Fixed.Circle.scale) (z i) +
    up (axisSum fun j => free A i j*u j) Fixed.Circle.scale

theorem filterTotal_eq (A : ArrayK) (z u : Axis → ℤ) (i : Axis) :
    filterTotal A z u i = query A z u i := by
  simp only [filterTotal,axisSum_eq,query]

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
