import N18.Radial.ChartBatchLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


def order : List Slot := [(true,0),(true,1),(true,2),(false,0),(false,1),(false,2)]

theorem order_ok : order.Nodup ∧ ∀ s : Slot, s ∈ order := by decide +kernel

namespace Ledger
variable {n : ℕ} (B : Ledger n) (k j : Fin n) (i l : Fin 22)
    (f : Slot → ℤ) (s : Slot)

def scatter (ts : List Slot) :=
  ts.foldl (fun q t => q.insert k (i,t) (f t)) B

theorem scatter_get {ts : List Slot} (h : ts.Nodup) :
    (B.scatter k i f ts).atKey j (l,s) =
    B.atKey j (l,s) + if k = j ∧ i = l ∧ s ∈ ts then f s else 0 := by
  induction ts generalizing B with
  | nil => simp [scatter]
  | cons t ts ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    change ((B.insert k (i,t) (f t)).scatter k i f ts).atKey j (l,s) = _
    rw [ih _ v,insert_get]
    by_cases a : k = j
    · subst k
      by_cases b : i = l
      · subst i
        by_cases e : t = s
        · subst t
          simp [u]
        · simp [e,Ne.symm e]
      · simp [b]
    · simp [a]

theorem scatter_all (a : Axis) :
    (B.scatter k i f order).atKey j a =
    B.atKey j a + if k = j ∧ i = a.1 then f a.2 else 0 := by
  rcases a with ⟨l,s⟩
  simp only [scatter_get _ _ _ _ _ _ _ order_ok.1,order_ok.2,and_true]

end Ledger
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
