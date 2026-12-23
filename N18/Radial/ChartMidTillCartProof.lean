import N18.Radial.ChartMidTillCart
import N18.Radial.ChartMidTillNoteProof

namespace N18.Radial.Fast.Refine.Latitude.Till

open Solve
open Chunks (Ledger)

def decode (xs : List Note) := xs.map Note.view

def read (x : Live) : Counter.Live := (x.1,x.2.map Note.view)

theorem enter_eq (xs : List Note) :
    read (xs.foldl enter (Ledger.zero 1,#[])) =
      (decode xs).foldl Counter.enter (Ledger.zero 1,#[]) := by
  have h (t : Live) (e : Note) : read (enter t e) = Counter.enter (read t) (Note.view e) := by
    by_cases h : e.value = 0 <;>
      simp only [enter,Counter.enter,deposit_eq,read,Note.view,h,↓reduceIte,Array.map_push]
  rw [Chunks.commuting read enter (fun s e => Counter.enter s (Note.view e)) h]
  simp [read,decode,List.foldl_map]

theorem release_eq (xs : Bids) (v : Sheet 1) :
    Counter.release (xs.map Note.view) v = ((release xs v).1,(release xs v).2.map Note.view) := by
  let f := fun S e => Counter.move (PriceRows.table v) S (Note.view e)
  have h (t : Live) (e : Note) : read (move (PriceRows.table v) t e) = f (read t) e := by
    simp only [f,Counter.move,move,less_eq,deposit_eq,read]
    cases h : Counter.less (PriceRows.table v) e.view 0 <;>
      simp only [Bool.false_eq_true,↓reduceIte,Array.map_push]
  have g : read (xs.foldl (move (PriceRows.table v)) (Ledger.zero 1,#[])) =
      (xs.map Note.view).foldl (Counter.move (PriceRows.table v)) (Ledger.zero 1,#[]) := by
    rw [← Array.foldl_toList,← Array.foldl_toList,Chunks.commuting _ _ _ h,
      Array.toList_map,List.foldl_map]
    simp [read,f]
  exact congrArg (fun s : Counter.Live => (s.1.view,s.2)) g.symm

def Offer.read (x : Offer) : Counter.Offer := ⟨x.price,x.mass,x.waiting.map Note.view⟩

theorem propose_eq (M : Market) (z D A : Sheet 1) (xs : Bids) (fuel last : Nat) (B : Sheet 1) :
    Counter.propose M z D A (xs.map Note.view) fuel last B =
      (propose M z D A xs fuel last B).read := by
  induction fuel generalizing last B with
  | zero => rfl
  | succ n ih =>
    rw [Counter.propose,propose]
    simp only [release_eq,Array.size_map,ih]
    split
    · rfl
    split <;> rfl

theorem next_eq (M : Market) (z D : Sheet 1) (xs : Bids) :
    Counter.next M z D (xs.map Note.view) = (next M z D xs).read := by
  simp only [Counter.next,next,release_eq,Array.size_map,propose_eq]
  split <;> rfl

theorem rounds_eq (M : Market) (z : Sheet 1) (fuel : Nat) (D : Sheet 1)
    (xs : Bids) (vs : List (Sheet 1)) :
    Counter.rounds M z fuel D (xs.map Note.view) vs = rounds M z fuel D xs vs := by
  induction fuel generalizing D xs vs with
  | zero => rfl
  | succ n ih =>
    rw [Counter.rounds,rounds]
    simp only [Array.isEmpty,Array.size_map,next_eq,Offer.read,ih]
    rfl

theorem guides_eq (xs : List Note) (R : Reserve) (M : Market) (fuel : ℕ) :
    guides xs R M fuel = Counter.guides (decode xs) R M fuel := by
  simp only [guides,Counter.guides,← enter_eq,read,rounds_eq]

end N18.Radial.Fast.Refine.Latitude.Till
