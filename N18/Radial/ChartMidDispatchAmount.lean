import N18.Radial.ChartMidDispatchMarks

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n : ℕ}

def amount (xs : List (Mark n)) (k : Fin n) (a : Axis) :=
  (xs.map (fun e => if e.2 = k then unit e.1 a else 0)).sum

theorem amount_append (xs ys : List (Mark n)) (k : Fin n) (a : Axis) :
    amount (xs ++ ys) k a = amount xs k a + amount ys k a := by
  simp [amount]

theorem amount_cons (e : Mark n) (xs : List (Mark n)) (k : Fin n) (a : Axis) :
    amount (e::xs) k a = (if e.2 = k then unit e.1 a else 0) + amount xs k a := by
  simp [amount]

theorem mark_amount (xs : List Note) (j k : Fin n) (a : Axis) :
    amount (mark j xs) k a = if j = k then total xs a else 0 := by
  induction xs with
  | nil => simp [mark,amount,total]
  | cons e xs ih =>
    change amount ((e,j)::mark j xs) k a = _
    rw [amount_cons,ih]
    split <;> simp_all [total]

theorem numbered_amount (vs : Array Level) (ks : List (Fin vs.size))
    (nd : ks.Nodup) (k : Fin vs.size) (a : Axis) :
    amount (numbered vs ks) k a = if k ∈ ks then total vs[k].bids.toList a else 0 := by
  induction ks with
  | nil => simp [numbered,amount]
  | cons j ks ih =>
    have h := List.nodup_cons.mp nd
    change amount (mark j vs[j].bids.toList ++ numbered vs ks) k a = _
    rw [amount_append,mark_amount,ih h.2]
    by_cases m : j = k
    · subst j
      simp [h.1]
    · simp [m,Ne.symm m]

theorem marks_amount (vs : Array Level) (h : ∀ v ∈ vs.toList, Valid v)
    (k : Fin vs.size) (a : Axis) :
    amount (marks vs) k a = (sheet vs).atKey k a := by
  rw [marks,numbered_amount vs _ (List.nodup_finRange _),if_pos (List.mem_finRange k),
    sheet,Sheet.atKey_ok]
  have v : vs[k] ∈ vs.toList := by
    rw [← enum vs]
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
  exact (h _ v a).symm

theorem amount_perm {xs ys : List (Mark n)} (h : xs.Perm ys) (k : Fin n) (a : Axis) :
    amount xs k a = amount ys k a :=
  (h.map (fun (e : Mark n) => if e.2 = k then unit e.1 a else 0)).sum_eq

end N18.Radial.Fast.Refine.Latitude.Dispatch
