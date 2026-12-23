import N18.Radial.ChartMidDispatchAmount

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open First First.Rules
variable {n : ℕ}

/-- This assignment depends only on the occurrence number. It is a
mathematical witness extracted from a successful direct settlement. -/
def choose (base : Fin n) (p : List (Fin n)) : ByRule.Rule n :=
  fun B w m =>
    let k := (p.drop B.entries.length).headD base
    B.push w ⟨k,k,w.weight⟩ m

theorem choose_pays (base : Fin n) (p : List (Fin n)) : Pays (choose base p) := by
  intro B w m H y h hy
  exact Step.push B m h ⟨h.pos.le,le_rfl⟩ hy

def write (B : Book n) (e : Mark n) :=
  let x := asset e.1
  B.push x.w ⟨e.2,e.2,x.w.weight⟩ x.m

def record (xs : List (Mark n)) := xs.foldl write (Book.empty n)

def applied (V : ByRule.Rule n) (B : Book n) (xs : List Note) :=
  xs.foldl (fun C e => V C (asset e).w (asset e).m) B

theorem script (base : Fin n) (p : List (Fin n)) (xs : List (Mark n)) (B : Book n)
    (h : p.drop B.entries.length = xs.map Prod.snd) :
    applied (choose base p) B (xs.map Prod.fst) = xs.foldl write B := by
  induction xs generalizing B with
  | nil => rfl
  | cons e xs ih =>
    have step : choose base p B (asset e.1).w (asset e.1).m = write B e := by
      rw [choose,h]
      rfl
    have tail : p.drop (write B e).entries.length = xs.map Prod.snd := by
      change p.drop (B.entries.length + 1) = _
      rw [← List.drop_drop,h]
      rfl
    simp only [applied,List.map_cons,List.foldl_cons,step]
    exact ih _ tail

theorem exists_rule (xs : List (Mark n)) (base : Fin n) :
    ∃ V : ByRule.Rule n, Pays V ∧
    applied V (Book.empty n) (xs.map Prod.fst) = record xs :=
  ⟨_,choose_pays base (xs.map Prod.snd),script _ _ _ _ rfl⟩

theorem write_table (B : Book n) (e : Mark n) :
    (write B e).table = B.table.deposit e.2 (asset e.1).w (asset e.1).w.weight := by
  simp only [write,Book.push,Sheet.update,sub_self]
  rw [Sheet.deposit,if_pos rfl]

theorem table_fold (xs : List (Mark n)) (B : Book n) (k : Fin n) (a : Axis) :
    (xs.foldl write B).table.atKey k a = B.table.atKey k a + amount xs k a := by
  induction xs generalizing B with
  | nil => simp [amount]
  | cons e xs ih =>
    rw [List.foldl_cons,ih,write_table,read,amount_cons,add_assoc,unit]

theorem sheet_ext {A B : Sheet n} (h : ∀ k i, A.atKey k i = B.atKey k i) : A = B := by
  apply Chunks.sheet_eq
  intro k j b
  fin_cases b
  · exact h k (j,true,0)
  · exact h k (j,true,1)
  · exact h k (j,true,2)
  · exact h k (j,false,0)
  · exact h k (j,false,1)
  · exact h k (j,false,2)

theorem table_eq (vs : Array Level) (h : ∀ v ∈ vs.toList, Valid v)
    (zs : List (Mark vs.size)) (q : (marks vs).Perm zs) :
    (record zs).table = sheet vs := by
  apply sheet_ext
  intro k i
  rw [record,table_fold,← amount_perm q,marks_amount vs h]
  simp only [Book.empty,initial,zero_add]

end N18.Radial.Fast.Refine.Latitude.Dispatch
