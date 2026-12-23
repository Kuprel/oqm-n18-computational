import N18.Radial.ChartMidCounter
import N18.Radial.ChartMidDepotProof

namespace N18.Radial.Fast.Refine.Latitude.Counter

open PriceRows (Block)
open Chunks (Grid Ledger)
variable {n : ℕ}

theorem less_eq (P : PriceRows.Table n) (s : Slip) (k : Fin n) :
    less P s k = Bracket.less P (view s).w s.a s.b k s.value := by
  simp only [less,Bracket.less,view,s.hv,s.hl,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  rfl

theorem scatter_eq (p : Grid n) (k : Fin n) (j : Fin 22) (v : Block) (m : UInt64) :
    scatter p k j v m = p.scatter k j v m := by
  have h : k.val * 22 + j.val < p.data.size := by rw [p.size]; omega
  simp only [scatter,Grid.scatter,Array.modify,Array.modifyM,dif_pos h]
  rfl

theorem deposit_eq (l : Ledger n) (k : Fin n) (s : Slip) :
    deposit l k s = Chunks.deposit l k (view s).w s.a s.b := by
  cases l with
  | plain => rfl
  | grid =>
    simp only [deposit,Chunks.deposit,scatter_eq,Desk.packed,view]
    rfl

end N18.Radial.Fast.Refine.Latitude.Counter
