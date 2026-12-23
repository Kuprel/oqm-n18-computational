import N18.Radial.ChartMidDispatchCart

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem propose_ok (P : Barter.Rates) (z D A : Sheet 1) (xs : Bids) (n k : ℕ) (B : Sheet 1) :
    Released xs (propose P z D A xs n k B) := by
  induction n generalizing k B with
  | zero => exact stop_ok xs
  | succ n ih =>
    rw [propose]
    split
    · exact stop_ok xs
    · split
      · exact release_ok _ _
      · exact ih _ _

theorem next_ok (P : Barter.Rates) (z D : Sheet 1) (xs : Bids) :
    Released xs (next P z D xs) := by
  rw [next]
  split
  · exact release_ok _ _
  · exact propose_ok _ _ _ _ _ _ _ _

def Valid (v : Level) := ∀ a, v.mass.atKey 0 a = total v.bids.toList a

def Held (D : Sheet 1) (ys xs : Bids) :=
  ∀ a, D.atKey 0 a = total (ys.toList ++ xs.toList) a

def listed (vs : List Level) := vs.flatMap fun v => v.bids.toList

def Complete (vs : List Level) (xs : List Note) : Prop :=
  vs ≠ [] ∧ (∀ v ∈ vs, Valid v) ∧ (listed vs).Perm xs

theorem finish_ok (D : Sheet 1) (ys xs : Bids) (vs : List Level)
    (h : Held D ys xs) (q : ∀ v ∈ vs, Valid v) :
    Complete (finish D ys xs vs) (ys.toList ++ xs.toList ++ listed vs) := by
  refine ⟨by simp [finish],?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with e|e
    · subst v
      intro a
      simpa only [Array.toList_append] using h a
    · exact q v e
  · simp [listed,finish]

theorem remove (D : Sheet 1) (ys xs : Bids) (q : Cart)
    (h : Held D ys xs) (e : Released xs q) :
    Held (Solve.minus D q.stock.view) ys q.waiting := by
  intro a
  have u := total_permute e.1 a
  rw [Cart.notes,total_append] at u
  rw [Solve.minus,Sheet.atKey_ok,h a,e.2 a,total_append,total_append]
  omega

theorem extend (xs ys : Bids) (q : Cart) (vs out : List Level)
    (e : Released xs q)
    (h : Complete out (ys.toList ++ q.waiting.toList ++ listed (⟨q.stock.view,q.taken⟩::vs))) :
    Complete out (ys.toList ++ xs.toList ++ listed vs) := by
  refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  have j : (q.waiting.toList ++ q.taken.toList).Perm xs.toList :=
    List.perm_append_comm.trans e.1
  have v := (j.append_left ys.toList).append_right (listed vs)
  simpa only [listed,List.flatMap_cons,List.append_assoc] using v

theorem rounds_ok (P : Barter.Rates) (z : Sheet 1) (ys : Bids)
    (fuel : ℕ) (D : Sheet 1) (xs : Bids) (vs : List Level)
    (h : Held D ys xs) (q : ∀ v ∈ vs, Valid v) :
    Complete (rounds P z ys fuel D xs vs) (ys.toList ++ xs.toList ++ listed vs) := by
  induction fuel generalizing D xs vs with
  | zero => exact finish_ok D ys xs vs h q
  | succ n ih =>
    rw [rounds]
    split
    · exact finish_ok D ys xs vs h q
    · dsimp only
      split
      · exact finish_ok D ys xs vs h q
      · let p := next P z D xs
        have a := next_ok P z D xs
        apply extend xs ys p vs _ a
        apply ih _ _ _ (remove _ _ _ p h a)
        intro v hv
        rcases List.mem_cons.mp hv with e|e
        · subst v
          exact a.2
        · exact q v e

theorem ticket_ok (P : Barter.Rates) (R : Reserve) (M : Market) (fuel : ℕ) (xs : Bids) :
    Complete (ticket P R M fuel (prepare xs)).toList xs.toList := by
  let A := prepare xs
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  obtain ⟨p,q⟩ := prepare_ok xs
  have u := rounds_ok P z A.taken fuel A.stock.view A.waiting [] q (by simp)
  simp only [ticket,List.toList_toArray]
  refine ⟨u.1,u.2.1,u.2.2.trans ?_⟩
  rw [show listed [] = [] by rfl,List.append_nil]
  exact p

end N18.Radial.Fast.Refine.Latitude.Dispatch
