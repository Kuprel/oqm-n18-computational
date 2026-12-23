import N18.Radial.ChartBatchScatter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


namespace Ledger
variable {n : ℕ} (B : Ledger n) (k j : Fin n) (A : Atom)

def deposit (m : ℤ) :=
  if m = 0 then B else
    let C := B.scatter k A.first (fun s => prodUp m (A.low s)) order
    C.scatter k A.second (fun s => prodUp m (A.high s)) order

def update (s : Share (Fin n)) :=
  (B.deposit s.lo A s.n).deposit s.hi A (A.weight-s.n)

variable {L : Layout} (d : L.Sites → ℤ) (p : L.Sites) (a : Axis)

theorem times_zero (m : ℤ) : prodUp m 0 = 0 ∧ prodUp 0 m = 0 := by
  simp [prodUp,up,down]

theorem deposit_get (m : ℤ) :
    (B.deposit k (make L d p) m).atKey j a = B.atKey j a +
      if k = j then prodUp m (L.featureWord p a) else 0 := by
  by_cases e : m = 0
  · subst m
    simp only [deposit,if_true,(times_zero _).2,ite_self,add_zero]
  rw [deposit,if_neg e,scatter_all,scatter_all,Layout.featureWord]
  simp only [make,eq_comm (a:=L.first p),eq_comm (a:=L.second p)]
  by_cases f : k = j
  · by_cases g : a.1 = L.first p
    · simp [f,g,L.separate p]
    · simp only [f,g,true_and,if_false,if_true,add_zero]
      split <;> simp [times_zero]
  · simp [f]

theorem update_get (s : Share (Fin n)) :
    (B.update (make L d p) s).atKey j a =
      B.atKey j a + s.allocate (L.weight57 p) j (L.featureWord p a) := by
  rw [update,deposit_get,deposit_get,Share.allocate,add_assoc]
  rfl

end Ledger
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
