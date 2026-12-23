import N18.Radial.ChartMidDispatchSlice

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def topIndex {n : ℕ} (h : 0<n) : Fin n := ⟨n-1,by omega⟩
def botIndex {n : ℕ} (h : 0<n) : Fin n := ⟨0,h⟩

def patch (vs : Array Level) (t z : List Note) (h : 0<vs.size) :=
  Dispatch.mark (topIndex h) t ++ Dispatch.mark (botIndex h) z ++ Dispatch.marks vs

theorem lookup (vs : Array Level) (x a : Level) (ys : List Level)
    (hv : vs.toList = x :: (ys ++ [a])) (k : Fin vs.size) :
    (k.val = 0 ∧ vs[k] = x) ∨ (k.val + 1 = vs.size ∧ vs[k] = a) ∨
      (0 < k.val ∧ k.val + 1 < vs.size ∧ vs[k] ∈ ys) := by
  have sz := congrArg List.length hv
  simp only [Array.length_toList,List.length_cons,List.length_append,List.length_nil] at sz
  have key := congrArg (fun l : List Level => l[k.val]?) hv
  change (vs.toList)[k.val]? = _ at key
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem k.isLt] at key
  have index (j : ℕ) (e : k.val = j) : some vs[k] = (x :: (ys ++ [a]))[j]? := by
    exact key.trans (congrArg (fun n : ℕ => (x :: (ys ++ [a]))[n]?) e)
  by_cases e : k.val = 0
  ·
    left
    exact ⟨e,by simpa using index 0 e⟩
  · obtain ⟨n,ne⟩ := Nat.exists_eq_succ_of_ne_zero e
    right
    by_cases l : n < ys.length
    · right
      refine ⟨by omega, by omega, ?_⟩
      have p : vs[k] = ys[n] := by
        simpa only [List.getElem?_cons_succ,List.getElem?_append_left l,
          List.getElem?_eq_getElem l,Option.some.injEq] using index _ ne
      rw [p]
      exact List.getElem_mem _
    · left
      have y : n = ys.length := by omega
      exact ⟨by omega,by simpa [y] using index _ ne⟩

theorem patch_perm {A : Bin} {vs : Array Level} {t z xs : List Note}
    (s : Slice z A.queue vs.toList [⟨A.top.view,#[]⟩]) (h : 0<vs.size)
    (p : (t ++ z ++ A.queue.toList).Perm xs) :
    ((patch vs t z h).map Prod.fst).Perm xs := by
  obtain ⟨x,ys,e,_,_,q⟩ := s
  simp only [patch,List.map_append,Dispatch.unmark,e]
  simpa [Dispatch.mark,Function.comp_def,Dispatch.listed] using
    (q.append_left (t ++ z)).trans p


end N18.Radial.Fast.Refine.Latitude.Streaming
