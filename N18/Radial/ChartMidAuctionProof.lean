import N18.Radial.ChartMidAuction
import N18.Radial.ChartMidVoucherProof

namespace N18.Radial.Fast.Refine.Latitude.Auction

open Express Solve

def bid (e : Asset) : Bidder := ⟨e.w,e.a,e.b,e.m⟩
def view (x : Live) : Chunks.Live := (x.1,x.2.map bid)

theorem enter_eq (xs : List Asset) :
    view (xs.foldl enter (Chunks.Ledger.zero 1,#[])) =
      xs.foldl Chunks.enter (Chunks.Ledger.zero 1,#[]) := by
  have h (t : Live) (e : Asset) : view (enter t e) = Chunks.enter (view t) e := by
    rw [enter,Chunks.enter]
    split
    · rfl
    simp only [view,Array.map_push]
    rfl
  rw [Chunks.commuting _ _ _ h]
  simp [view]

theorem release_eq (xs : Bids) (v : Sheet 1) :
    Tender.release (xs.map bid) v = ((release xs v).1,(release xs v).2.map bid) := by
  let f := fun S e => Tender.move (PriceRows.table v) S (bid e)
  have h (t : Live) (e : Asset) : view (move (PriceRows.table v) t e) = f (view t) e := by
    simp only [f,Tender.move,bid,move,e.ha,e.hb,Bracket.less_ok,decide_eq_true_eq]
    split
    · rfl
    simp only [view,Array.map_push,bid,e.ha,e.hb]
  have g : view (xs.foldl (move (PriceRows.table v)) (Chunks.Ledger.zero 1,#[])) =
      (xs.map bid).foldl (Tender.move (PriceRows.table v)) (Chunks.Ledger.zero 1,#[]) := by
    rw [← Array.foldl_toList,← Array.foldl_toList,Chunks.commuting _ _ _ h,
      Array.toList_map,List.foldl_map]
    simp [view,f]
  exact congrArg (fun s : Chunks.Live => (s.1.view,s.2)) g.symm

def Offer.view (x : Offer) : Joint.Offer := ⟨x.price,x.mass,x.waiting.map bid⟩

theorem propose_eq (M : Market) (z D A : Sheet 1) (xs : Bids) (fuel last : Nat) (B : Sheet 1) :
    Tender.propose M z D A (xs.map bid) fuel last B =
      (propose M z D A xs fuel last B).view := by
  induction fuel generalizing last B with
  | zero => rfl
  | succ n ih =>
    rw [Tender.propose,propose]
    simp only [release_eq,Array.size_map,ih]
    split
    · rfl
    split <;> rfl

theorem next_eq (M : Market) (z D : Sheet 1) (xs : Bids) :
    Tender.next M z D (xs.map bid) = (next M z D xs).view := by
  simp only [Tender.next,next,release_eq,Array.size_map,propose_eq]
  split <;> rfl

theorem rounds_eq (M : Market) (z : Sheet 1) (fuel : Nat) (D : Sheet 1)
    (xs : Bids) (vs : List (Sheet 1)) :
    Tender.rounds M z fuel D (xs.map bid) vs = rounds M z fuel D xs vs := by
  induction fuel generalizing D xs vs with
  | zero => rfl
  | succ n ih =>
    rw [Tender.rounds,rounds]
    simp only [Array.isEmpty,Array.size_map,next_eq,Offer.view,ih]
    rfl

theorem guides_eq : guides = Tender.guides := by
  funext xs R M fuel
  simp only [guides,Tender.guides,Chunks.debit,← enter_eq,Chunks.Live.view,view,rounds_eq]

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} :
    run (r:=r) (c:=c) = Joint.run := by
  rw [← Bracket.run_eq]
  funext D dy X H depth fuel R M
  unfold run Bracket.run
  rw [guides_eq]

end N18.Radial.Fast.Refine.Latitude.Auction
