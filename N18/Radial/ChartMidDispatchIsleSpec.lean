import N18.Radial.ChartMidDispatchIsleSale
import N18.Radial.ChartMidDispatchIsleNet
import N18.Radial.ChartMidDispatchIsleStock

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open First.Rules
open Scale (Pilot)

structure Spec (r : Fin 13 → ℕ) (c : ℕ) where
  choice : Reach.Rules
  tariff : PriceRows.Table 1
  left : Signed (fun i => r i+1) (c+1)
  right : Signed (fun i => r i+1) (c+1)
  size : ℕ
  tick : ℕ
  count : ℕ
  small : tick < count

variable {r : Fin 13 → ℕ} {c n : ℕ}

def Spec.result (v : Spec r c) := Turn.chord v.tick v.count v.left v.right

def account (v : Spec r c) (Z : Test r c) (H : Cache 13 Word) (V : ByRule.Rule n) :=
  let T := Depot.board (r:=r) (c:=c) Z.board
  net v.tariff v.size v.tick v.count (lot v.choice T {Z with signed := v.left} v.right H) V

def ValidRule (Z : Test r c) (H : Cache 13 Word) (R : Reserve) (M : Market) :=
  ∃ (v : Spec r c) (n : ℕ), ∃ V : ByRule.Rule n, Pays V ∧
    Z.signed = v.result ∧ score (account v Z H V) R M = true

theorem certified (z : Reach.Rules) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X Y : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M N : Market) (fuel : ℕ) (q : Sheet 1)
    (cut : ℕ) (extra : ℤ) (prior : Option Pilot) (v : Pilot) (k den : ℕ) (hkd : k < den)
    (U : Market) (u : U = M ∨ U = N)
    (h : Spur.solve q R M N (load (PriceRows.table q) k den
      (stock z (PriceRows.table q) (Depot.board (r:=r) (c:=c) D)
       (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ Y H))
        fuel cut extra prior = some v) :
    ValidRule (r:=r) (c:=c) ⟨D,Turn.chord k den X Y,dy,Word.zero,false,d⟩ H R U := by
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,d⟩
  let T := Depot.board (r:=r) (c:=c) D
  let P := PriceRows.table q
  let spec : Spec r c := ⟨z,P,X,Y,m,k,den,hkd⟩
  have a := computed z P T Z Y H m k den hd
  obtain ⟨n,V,p,t⟩ := sold q R M N _ _ _ _ _ _ _ h a u
  rw [net_eq] at t
  exact ⟨spec,n,V,p,rfl,t⟩

end N18.Radial.Fast.Refine.Latitude.Isle
