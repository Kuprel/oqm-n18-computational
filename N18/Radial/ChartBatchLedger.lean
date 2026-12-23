import N18.Radial.ChartBatchIndex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


structure Ledger (n : ℕ) where
  data : Array ℤ
  size : data.size = n*132

namespace Ledger
variable {n : ℕ} (B : Ledger n) (k j : Fin n) (a b : Axis) (x : ℤ)

def empty (n : ℕ) : Ledger n :=
  ⟨Array.replicate (n*132) 0,by simp⟩

theorem valid : indexOf k a < B.data.size := by
  rw [B.size,indexOf]
  have := axis_lt a
  omega

def atKey : ℤ := B.data[indexOf k a]'(B.valid k a)

def insert : Ledger n :=
  ⟨B.data.modify (indexOf k a) (· + x),by rw [Array.size_modify,B.size]⟩

theorem empty_get : (empty n).atKey k a = 0 := by
  simp [empty,atKey]

theorem insert_get : (B.insert k a x).atKey j b =
    B.atKey j b + if k = j ∧ a = b then x else 0 := by
  simp only [insert,atKey,Array.getElem_modify,index_eq]
  split <;> simp

end Ledger
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
