import N18.Radial.ChartBatchTotals

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


def axisAt (a : ℕ) : Axis :=
  (⟨a/6%22, Nat.mod_lt _ (by decide)⟩,decide (a%6 < 3),⟨a%3,Nat.mod_lt _ (by decide)⟩)

theorem axisAt_eq : ∀ a : Axis, axisAt (axisIndex a) = a := by decide +kernel

namespace Ledger
variable {n : ℕ}

def decode (v : Fin (n*132)) : Fin n × Axis :=
  (⟨v.val / 132,by omega⟩,axisAt (v.val%132))

theorem decode_eq (B : Ledger n) (k : Fin n) (a : Axis) :
    decode (n:=n) ⟨indexOf k a,by rw [← B.size]; exact B.valid k a⟩ = (k,a) := by
  have := axis_lt a
  simp only [decode,indexOf,Prod.mk.injEq,Fin.ext_iff]
  exact ⟨by omega,by rw [show (k.val*132+axisIndex a)%132 = axisIndex a by omega,axisAt_eq]⟩

def tabulate (f : Fin n → Axis → ℤ) : Ledger n :=
  ⟨Array.ofFn fun i : Fin (n*132) => f (decode i).1 (decode i).2,by simp⟩

theorem tabulate_eq (f : Fin n → Axis → ℤ) : (tabulate f).atKey = f := by
  funext k a
  have h := decode_eq (tabulate f) k a
  simp only [atKey,tabulate,Array.getElem_ofFn,h]

end Ledger

def cached (f : Axis → ℤ) :=
  let data := Ledger.tabulate (n:=1) fun _ => f
  data.atKey 0

theorem cached_eq (f : Axis → ℤ) : cached f = f := by
  simp only [cached,Ledger.tabulate_eq]

def cacheMatrix (A : ArrayK) :=
  let rows := Ledger.tabulate (n:=132) fun i => A (axisAt i)
  fun a => rows.atKey ⟨axisIndex a,axis_lt a⟩

theorem cacheMatrix_eq (A : ArrayK) : cacheMatrix A = A := by
  simp only [cacheMatrix,Ledger.tabulate_eq,axisAt_eq]

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
