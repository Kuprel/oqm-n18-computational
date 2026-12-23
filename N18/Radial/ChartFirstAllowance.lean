import N18.Radial.ChartFirstMarked
import N18.Radial.ChartFirstReserve

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


variable (L : Layout)

def build (u : Reserve) (p : L.Sites) : Reserve :=
  ⟨u.spare + excess L p,u.zero + zeroCharge L p⟩

theorem allowance_eq :
    allowance (Fast.board L) = Batch.walk L (build L) (Reserve.mk 0 0) := by
  rw [allowance,Batch.walk]
  apply Fast.fold_through id
  intro u i
  apply Fast.fold_through id
  intro v j
  apply Fast.fold_through id
  intro w k
  apply Fast.four_through id
  intro z g
  have h := Fast.site_ok (Fast.latitude L i j) (Fast.direction L k) g
  have e := Fast.weights_atom L i j k g (fun _ => 0)
  rw [Fast.board_site]
  simp only [h.2.1,h.2.2,e,Batch.Atom.spill_eq,Batch.Atom.equator_eq]
  rfl

theorem spare_eq : (allowance (Fast.board L)).spare = extra L := by
  rw [allowance_eq]
  exact (Batch.walk_sum L (build L) ⟨0,0⟩ Reserve.spare (excess L)
    (fun _ _ => rfl)).trans (zero_add _)

theorem zero_eq : (allowance (Fast.board L)).zero = zeroTotal L := by
  rw [allowance_eq]
  exact (Batch.walk_sum L (build L) ⟨0,0⟩ Reserve.zero (zeroCharge L)
    (fun _ _ => rfl)).trans (zero_add _)

variable {n : ℕ} (B : Book n) (A : Fixed.ArrayK) (q : ℕ)

def prices := B.prices (allowance (Fast.board L)) (Fast.formMarket A) q

def estimate (b : Bool) (k : Fin n) :=
  query A (limit L A (quantize q)) (cumulative B.table.atKey b k)

theorem prices_eq (k : Fin n) (i : Axis) :
    (prices L B A q).atKey k i = Fixed.up (estimate L B A q true k i + estimate L B A q false k i) 2 := by
  rw [prices,Book.prices,Fast.Sheet.key_ok,Fast.market_ok,Batch.Count.actual]
  simp only [Batch.cacheMatrix_eq,Batch.cached_eq,Batch.Ledger.tabulate_eq,Batch.accumulate_eq,
    Batch.filterTotal_eq,Fast.Totals.see,Book.balance,spare_eq,zero_eq,estimate]
  rfl

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
