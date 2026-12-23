import N18.Radial.ChartMidDispatch
import N18.Radial.ChartLatitudeBorrow

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n : ℕ}

def asset (e : Note) := Counter.view e.view

def portion (w : Weights) (a : Axis) :=
  (if w.first = a.1 then prodUp w.weight (w.low a.2) else 0) +
  (if w.second = a.1 then prodUp w.weight (w.high a.2) else 0)

def unit (e : Note) (a : Axis) := portion (asset e).w a

def total (xs : List Note) (a : Axis) := (xs.map (fun e => unit e a)).sum

theorem initial (k : Fin n) (a : Axis) : (Sheet.zero n).atKey k a = 0 := by
  simp [Sheet.atKey,Sheet.zero]

theorem read (D : Sheet n) (w : Weights) (k j : Fin n) (a : Axis) :
    (D.deposit k w w.weight).atKey j a =
      D.atKey j a + if k = j then portion w a else 0 := by
  by_cases h : w.weight = 0
  · simp [Sheet.deposit,h,portion,prodUp,up]
  rw [Sheet.key_ok,Sheet.deposit_ok _ _ _ _ 0,Batch.Ledger.deposit,if_neg h,
    Batch.Ledger.scatter_all,Batch.Ledger.scatter_all]
  by_cases e : k = j
  · simp only [Weights.atom,e,true_and,portion,Sheet.key_ok,if_true,add_assoc]
    rfl
  · simp [e,Sheet.key_ok]

theorem deposit (D : Ledger n) (e : Note) (k : Fin n) :
    (Till.deposit D k e).view = D.view.deposit k (asset e).w (asset e).w.weight := by
  rw [Till.deposit_eq,Counter.deposit_eq,Chunks.view_deposit]
  have h : e.view.a = PriceRows.row (asset e).w.low := e.view.ha
  have g : e.view.b = PriceRows.row (asset e).w.high := e.view.hb
  rw [h,g]
  exact (Posting.deposit_eq D.view k (asset e).w).trans (First.dense_deposit _ _ _ _)

theorem read_one (D : Ledger 1) (e : Note) (a : Axis) :
    (Till.deposit D 0 e).view.atKey 0 a = D.view.atKey 0 a + unit e a := by
  rw [deposit,read,if_pos rfl,unit]

theorem total_append (xs ys : List Note) (a : Axis) :
    total (xs ++ ys) a = total xs a + total ys a := by
  simp [total]

theorem total_permute {xs ys : List Note} (h : xs.Perm ys) (a : Axis) :
    total xs a = total ys a :=
  (h.map (fun e => unit e a)).sum_eq

theorem total_push (xs : Bids) (e : Note) (a : Axis) :
    total (xs.push e).toList a = total xs.toList a + unit e a := by
  simp [total]

end N18.Radial.Fast.Refine.Latitude.Dispatch
