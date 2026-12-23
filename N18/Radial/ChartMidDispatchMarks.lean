import N18.Radial.ChartMidDispatchLevels

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n : ℕ}

abbrev Mark (n : ℕ) := Note × Fin n

def mark (k : Fin n) (xs : List Note) : List (Mark n) := xs.map (fun e => (e,k))

def numbered (vs : Array Level) (ks : List (Fin vs.size)) :=
  ks.flatMap (fun k => mark k vs[k].bids.toList)

def marks (vs : Array Level) := numbered vs (List.finRange vs.size)

theorem enum (vs : Array Level) :
    (List.finRange vs.size).map (fun i => vs[i]) = vs.toList := by
  have e := congrArg Array.toList (Array.ofFn_getElem (xs:=vs))
  rw [Array.toList_ofFn] at e
  rw [List.finRange,List.map_ofFn]
  exact e

theorem unmark (vs : Array Level) : (marks vs).map Prod.fst = listed vs.toList := by
  rw [listed,← enum vs,List.flatMap_map]
  simp [marks,numbered,mark,List.map_flatMap,Function.comp_def]

theorem paid_marks (vs : Array Level) (P : PriceRows.Table vs.size)
    (h : (List.finRange vs.size).all (fun k => vs[k].bids.all (fun x => Till.paid P (x,k))) = true) :
    ∀ t ∈ marks vs, Till.paid P t = true := by
  intro t ht
  obtain ⟨k,hk,hw⟩ := List.mem_flatMap.mp ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  have hb := List.all_eq_true.mp h k hk
  rw [← Array.all_toList] at hb
  exact List.all_eq_true.mp hb e he

/-- Take an assignment of occurrences, which can have repeated notes, back
to the original order of the chart traversal. -/
theorem reorder (zs : List (Mark n)) (xs : List Note)
    (h : (zs.map Prod.fst).Perm xs) :
    ∃ ys, zs.Perm ys ∧ ys.map Prod.fst = xs := by
  induction xs generalizing zs with
  | nil =>
    have u := h.length_eq
    simp at u
    subst zs
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons x xs ih =>
    have u : x ∈ zs.map Prod.fst := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp u
    obtain ⟨a,b,rfl⟩ := List.append_of_mem ht
    have p : (a ++ t :: b).Perm (t :: (a ++ b)) := List.perm_middle
    have g : (t.1 :: (a ++ b).map Prod.fst).Perm (t.1 :: xs) :=
      (p.symm.map Prod.fst).trans h
    obtain ⟨ys,hys,hmap⟩ := ih _ g.cons_inv
    exact ⟨t::ys,p.trans (hys.cons t),by simp [hmap]⟩

end N18.Radial.Fast.Refine.Latitude.Dispatch
