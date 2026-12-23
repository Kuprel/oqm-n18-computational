import N18.Radial.ChartMidCart
import N18.Radial.ChartMidClaspProof

namespace N18.Radial.Fast.Refine.Latitude.Counter

open Solve
open Chunks (Ledger)

def read (x : Live) : Auction.Live := (x.1,x.2.map view)

theorem enter_eq (xs : List Slip) :
    read (xs.foldl enter (Ledger.zero 1,#[])) =
      (decode xs).foldl Auction.enter (Ledger.zero 1,#[]) := by
  have h (t : Live) (e : Slip) : read (enter t e) = Auction.enter (read t) (view e) := by
    by_cases h : e.value = 0 <;>
      simp only [enter,Auction.enter,deposit_eq,read,view,h,↓reduceIte,Array.map_push]
  rw [Chunks.commuting read enter (fun s e => Auction.enter s (view e)) h]
  simp [read,decode,List.foldl_map]

theorem release_eq (xs : Bids) (v : Sheet 1) :
    Auction.release (xs.map view) v = ((release xs v).1,(release xs v).2.map view) := by
  let f := fun S e => Auction.move (PriceRows.table v) S (view e)
  have h (t : Live) (e : Slip) : read (move (PriceRows.table v) t e) = f (read t) e := by
    by_cases h : less (PriceRows.table v) e 0
    · rw [less_eq] at h
      simp only [view] at h
      simp only [f,Auction.move,move,less_eq,deposit_eq,read,view,h,↓reduceIte]
    · rw [less_eq] at h
      simp only [view] at h
      simp only [f,Auction.move,move,less_eq,read,view,h,Bool.false_eq_true,↓reduceIte,Array.map_push]
  have g : read (xs.foldl (move (PriceRows.table v)) (Ledger.zero 1,#[])) =
      (xs.map view).foldl (Auction.move (PriceRows.table v)) (Ledger.zero 1,#[]) := by
    rw [← Array.foldl_toList,← Array.foldl_toList,Chunks.commuting _ _ _ h,
      Array.toList_map,List.foldl_map]
    simp [read,f]
  exact congrArg (fun s : Auction.Live => (s.1.view,s.2)) g.symm

def Offer.read (x : Offer) : Auction.Offer := ⟨x.price,x.mass,x.waiting.map view⟩

theorem propose_eq (M : Market) (z D A : Sheet 1) (xs : Bids) (fuel last : Nat) (B : Sheet 1) :
    Auction.propose M z D A (xs.map view) fuel last B =
      (propose M z D A xs fuel last B).read := by
  induction fuel generalizing last B with
  | zero => rfl
  | succ n ih =>
    rw [Auction.propose,propose]
    simp only [release_eq,Array.size_map,ih]
    split
    · rfl
    split <;> rfl

theorem next_eq (M : Market) (z D : Sheet 1) (xs : Bids) :
    Auction.next M z D (xs.map view) = (next M z D xs).read := by
  simp only [Auction.next,next,release_eq,Array.size_map,propose_eq]
  split <;> rfl

theorem rounds_eq (M : Market) (z : Sheet 1) (fuel : Nat) (D : Sheet 1)
    (xs : Bids) (vs : List (Sheet 1)) :
    Auction.rounds M z fuel D (xs.map view) vs = rounds M z fuel D xs vs := by
  induction fuel generalizing D xs vs with
  | zero => rfl
  | succ n ih =>
    rw [Auction.rounds,rounds]
    simp only [Array.isEmpty,Array.size_map,next_eq,Offer.read,ih]
    rfl

theorem guides_eq (xs : List Slip) (R : Reserve) (M : Market) (fuel : ℕ) :
    guides xs R M fuel = Auction.guides (decode xs) R M fuel := by
  simp only [guides,Auction.guides,← enter_eq,read,rounds_eq]

end N18.Radial.Fast.Refine.Latitude.Counter
