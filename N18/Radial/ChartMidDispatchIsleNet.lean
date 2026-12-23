import N18.Radial.ChartMidDispatchIsleVisit

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open LocalSplit (debit debit_eq)
open Dispatch (applied)

variable {r : Fin 13 → ℕ} {c n : ℕ}

def post (P : PriceRows.Table 1) (m k den : ℕ) (V : ByRule.Rule n) (B : Book n) (v : Lot) :=
  if fixed P (v.write m) then
    debit V v.choice.z 0 v.spacing v.floor (Border.shared v.x v.y) B
  else
    debit V v.choice.z (min v.choice.depth m) v.spacing v.floor (pick k den v.x v.y) B

def net (P : PriceRows.Table 1) (m k den : ℕ) (v : Cell r c → Lot) (V : ByRule.Rule n) :=
  walk (fun B x => post P m k den V B (v x)) (Book.empty n)

theorem post_eq (P : PriceRows.Table 1) (m k den : ℕ) (V : ByRule.Rule n) (xs : Bids) (v : Lot) :
    applied V (Book.empty _) (revise P m k den xs v).toList =
      post P m k den V (applied V (Book.empty _) xs.toList) v := by
  rw [revise,post]
  split
  · exact debit_eq _ _ _ _ _ _ _ _
  · exact debit_eq _ _ _ _ _ _ _ _

theorem net_eq (P : PriceRows.Table 1) (m k den : ℕ) (v : Cell r c → Lot) (V : ByRule.Rule n) :
    applied V (Book.empty _) (ordered P m k den v).toList = net P m k den v V := by
  let f := fun A x => revise P m k den A (v x)
  let g := fun B x => post P m k den V B (v x)
  exact visit_rel (fun (A : Bids) B => applied V (Book.empty n) A.toList = B) f g #[] (Book.empty n)
    rfl (fun A _ x h => by rw [←h]; exact post_eq _ _ _ _ _ _ _)

end N18.Radial.Fast.Refine.Latitude.Isle
