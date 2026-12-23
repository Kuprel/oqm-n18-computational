import N18.Radial.ChartMidMeridianLocker
import N18.Radial.ChartMidMeridianGateProof
import N18.Radial.ChartLatitudeMeridianSparse

namespace N18.Radial.TinyNative.Delta.Meridian.Locker
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.LatitudeBand.Grid (payKey_get)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def part (p : Vane.Pane) (q : Row ℚ) (i : Axis) (e : Key × ℚ) :=
  if i.1 = e.1 then Meridian.portion p q i else 0

def amount (i : Axis) (t : Balance.Cell × ℚ) :=
  let A := t.1.info
  let P := A.band.P
  (P.e.caps.map (part P (Dock.reduced A t.2) i)).sum

def fullCost (i : Axis) (z : Balance.Cell) := amount i (z,z.info.band.high)

def charge (i : Axis) (z : Note) := if z.full then fullCost i z.cell else 0

def bills (i : Axis) (zs : List Note) := (zs.map (charge i)).sum

def cells (s : Ledger) := s.kept.map Note.cell

def Correct (z : Note) := z.stamp = Gate.reserve z.cell

def Valid (s : Ledger) :=
  (∀ z ∈ s.kept, Correct z) ∧ (∀ i, s.fixed.get i = bills i s.kept)

theorem empty_get (i : Axis) : empty.get i = 0 := by
  change TinyNative.Delta.entry (if i.2.1 then Quick.empty else Quick.empty) i = 0
  rw [ite_self,empty_cell]

theorem post_get (v : Meter.Grid) (t : Balance.Cell × ℚ) (i : Axis) :
    (Front.post v t).get i = v.get i + amount i t := by
  have h (p : Vane.Pane) (q : Row ℚ) (xs : List (Key × ℚ)) :
      (xs.foldl (payKey p q) v).get i = v.get i + (xs.map (part p q i)).sum := by
    induction xs generalizing v with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons,ih,payKey_get,List.map_cons,List.sum_cons,add_assoc]
      rfl
  exact h _ _ _

theorem debit_get (p : Vane.Pane) (q : Row ℚ) (v : Meter.Grid) (i : Axis) (e : Key × ℚ) :
    (debit p q v e).get i = v.get i - part p q i e := by
  have h (s : Meter.Grid) : s.get i = TinyNative.Delta.entry (if i.2.1 then s.pos else s.neg) i := rfl
  rw [h,h]
  by_cases a : i.1 = e.1
  · rcases i with ⟨j,b,l⟩
    change j = e.1 at a
    subst j
    cases b <;> simp [debit,paid_cell,get_ofFn,part,Table.ceilPair_eq,portion,
      Shifted.mean,Shifted.radial,sub_eq_add_neg]
  cases h : i.2.1 <;> simp [debit,paid_cell,part,a]

theorem remove_get (v : Meter.Grid) (z : Balance.Cell) (i : Axis) :
    (remove v z).get i = v.get i - fullCost i z := by
  have h (p : Vane.Pane) (q : Row ℚ) (xs : List (Key × ℚ)) :
      (xs.foldl (debit p q) v).get i = v.get i - (xs.map (part p q i)).sum := by
    induction xs generalizing v with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons,ih,debit_get,List.map_cons,List.sum_cons,sub_sub]
  exact h _ _ _

theorem loose_get (z : Note) (v : Meter.Grid) (i : Axis) :
    (loose z v).get i = v.get i - charge i z := by
  cases h : z.full <;> simp [loose,h,remove_get,charge]

theorem fill_get (z : Note) (v : Meter.Grid) (i : Axis) :
    (fill z v).get i = v.get i + fullCost i z.cell - charge i z := by
  cases h : z.full <;> simp [fill,h,Wave.post_eq,post_get,charge,fullCost]

end N18.Radial.TinyNative.Delta.Meridian.Locker
