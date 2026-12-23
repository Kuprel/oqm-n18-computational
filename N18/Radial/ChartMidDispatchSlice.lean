import N18.Radial.ChartMidDispatchSupport

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Running (zs : List Note) (D : Sheet 1) (xs : Bids) :=
  ∀ a, D.atKey 0 a = Dispatch.total zs a + Dispatch.total xs.toList a

def Slice (zs : List Note) (xs : Bids) (all rest : List Level) :=
  ∃ x ys, all = x :: (ys ++ rest) ∧ Running zs x.mass x.bids ∧
    (∀ y ∈ ys, Dispatch.Valid y) ∧
    (x.bids.toList ++ Dispatch.listed ys).Perm xs.toList

theorem at_end (zs : List Note) (D : Sheet 1) (xs : Bids) (rest : List Level)
    (h : Running zs D xs) : Slice zs xs (Dispatch.finish D #[] xs rest) rest := by
  refine ⟨⟨D,xs⟩,[],?_,h,by simp,?_⟩
  · simp [Dispatch.finish]
  · simp [Dispatch.listed]

theorem reduce (zs : List Note) (D : Sheet 1) (xs : Bids) (q : Dispatch.Cart)
    (h : Running zs D xs) (e : Dispatch.Released xs q) :
    Running zs (Solve.minus D q.stock.view) q.waiting := by
  intro a
  have u := Dispatch.total_permute e.1 a
  rw [Dispatch.Cart.notes,Dispatch.total_append] at u
  rw [Solve.minus,Sheet.atKey_ok,h a,e.2 a]
  omega

theorem released (zs : List Note) (xs : Bids) (q : Dispatch.Cart)
    (all rest : List Level) (e : Dispatch.Released xs q)
    (h : Slice zs q.waiting all (⟨q.stock.view,q.taken⟩::rest)) :
    Slice zs xs all rest := by
  obtain ⟨v,vs,rfl,u,b,p⟩ := h
  let a := Level.mk q.stock.view q.taken
  refine ⟨v,vs ++ [a],by simp [a],u,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with o|o
    · exact b y o
    · rw [List.mem_singleton.mp o]
      exact e.2
  · have j : (q.waiting.toList ++ q.taken.toList).Perm xs.toList :=
      List.perm_append_comm.trans e.1
    simpa only [Dispatch.listed,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,a] using (p.append_right q.taken.toList).trans j

theorem rounds_ok (P : Barter.Rates) (z : Sheet 1) (zs : List Note) (fuel : ℕ)
    (D : Sheet 1) (xs : Bids) (rest : List Level) (h : Running zs D xs) :
    Slice zs xs (Dispatch.rounds P z #[] fuel D xs rest) rest := by
  induction fuel generalizing D xs rest with
  | zero => exact at_end _ _ _ _ h
  | succ n ih =>
    rw [Dispatch.rounds]
    split
    · exact at_end _ _ _ _ h
    · dsimp only
      split
      · exact at_end _ _ _ _ h
      · let q := Dispatch.next P z D xs
        have e := Dispatch.next_ok P z D xs
        apply released _ _ q _ _ e
        exact ih _ _ _ (reduce _ _ _ _ h e)

theorem ticket_ok (P : Barter.Rates) (R : Reserve) (M : Market) (fuel : ℕ)
    (A : Bin) (zs : List Note) (q : Tracks A.pool A.queue.toList)
    (z : Tracks A.bottom zs) :
    Slice zs A.queue (ticket P R M fuel A).toList [⟨A.top.view,#[]⟩] := by
  have h : Running zs (sum A.pool.view A.bottom.view) A.queue := by
    intro a
    rw [sum,Sheet.atKey_ok,q a,z a,add_comm]
  simp only [ticket,List.toList_toArray]
  exact rounds_ok _ _ _ _ _ _ _ h

end N18.Radial.Fast.Refine.Latitude.Streaming
