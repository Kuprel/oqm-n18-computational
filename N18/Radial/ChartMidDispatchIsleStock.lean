import N18.Radial.ChartMidDispatchIsleVisit

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 160000


open Streaming (Accounted)

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem stock_eq (R : Reach.Rules) (P : PriceRows.Table 1) (T : Depot.Roots r c)
    (Z : Test r c) (Y : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (m : ℕ) (h : Z.depth ≤ m) :
    (arrange P m (lot R T Z Y H)).write P m =
      stock R P T (Forest.prepare (r:=r) (c:=c) Z.board Z.dy m) Z Y H := by

  have adjust (d : ℕ) : min (min d Z.depth) m = min d Z.depth := min_eq_left (le_trans (min_le_right _ _) h)
  have stencil (i : Fin 13) (j : Fin (r i)) (l : Fin c) (g : Pair) :
      (lot R T Z Y H (g,⟨i,j⟩,l)).write m =
       let F := Forest.prepare (r:=r) (c:=c) Z.board Z.dy m
       let W := Posting.spacing Z i j
       let d := Posting.ground H i W
       let u := R.atPair g
       (⟨⟨u.z,min u.depth Z.depth⟩,(F.get i).get j,Terrace.baseLine (g.1 && g.2) d,
         Till.square i (Till.row T Z.signed i) j l g,
         Till.square i (Till.row T Y i) j l g⟩ : Batch) := by
    simp only [lot,Lot.write,adjust,
      Forest.prepare,keep_ok,cache_ok,Forest.spacing_eq Z,LocalSplit.site,Posting.ground,
      ShortProduct.Bolt.mul_eq,ShortProduct.mul_eq]
    rfl

  let F := Forest.prepare (r:=r) (c:=c) Z.board Z.dy m
  let event : Cell r c → Batch := fun x =>
    let i := x.2.1.1
    let j := x.2.1.2
    let l := x.2.2
    let g := x.1
    let W := Posting.spacing Z i j
    let d := Posting.ground H i W
    let u := R.atPair g
    ⟨⟨u.z,min u.depth Z.depth⟩,(F.get i).get j,Terrace.baseLine (g.1 && g.2) d,
       Till.square i (Till.row T Z.signed i) j l g,
       Till.square i (Till.row T Y i) j l g⟩
  let init : Stock := ⟨Streaming.empty,#[]⟩
  have beg : District.write P m start = init := by
    simp only [District.write,start,Array.map_empty]
    rfl
  have p : ∀ x, Lot.write m (lot R T Z Y H x) = event x :=
    fun ⟨g,⟨i,j⟩,l⟩ => stencil i j l g
  let f := fun A x => District.enter P m A (lot R T Z Y H x)
  let g := fun B x => feed P (event x) B
  have e := visit_rel (fun A B => District.write P m A = B) f g start init beg
    (by
      intro A B x h
      dsimp only [f,g]
      rw [enter_ok,p,h])
  exact e

theorem computed (R : Reach.Rules) (P : PriceRows.Table 1) (T : Depot.Roots r c)
    (Z : Test r c) (Y : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (m k den : ℕ) (h : Z.depth ≤ m) :
    Accounted P
      (load P k den (stock R P T (Forest.prepare (r:=r) (c:=c) Z.board Z.dy m) Z Y H))
      (ordered P m k den (lot R T Z Y H)).toList := by
  rw [← stock_eq R P T Z Y H m h,← trial_ok]
  obtain ⟨t,z,w,u,v,p,a,b⟩ := Streaming.sorted P
    ((arrange P m (lot R T Z Y H)).trial m k den)
  exact ⟨t,z,w.trans (sorted P m k den (lot R T Z Y H)),u,v,p,a,b⟩

end N18.Radial.Fast.Refine.Latitude.Isle
