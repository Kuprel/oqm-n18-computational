import N18.Radial.ChartMidMeridianRecallRecord

namespace N18.Radial.TinyNative.Delta.Meridian.Recall
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.Details (contribution fold_add)

set_option maxRecDepth 8192
set_option maxHeartbeats 660000

def aligned (xs : List Item) (v : Delta) (u : Aside.Pending) :=
  parcels v = u.kept ∧
  (∀ i, v.sum.get i = u.sum.get i + bills i xs) ∧
  (∀ i, u.sum.get i = bills i v.kept)

theorem aligned_add (p : Meter.Grid) (x : Item) (xs : List Item)
    (v : Delta) (u : Aside.Pending) (h : aligned (x :: xs) v u) :
    aligned xs (record (Coupon.ready p) v x) (Aside.add p u x.b) := by
  refine ⟨record_keys p v u x h.1,?_,?_⟩
  · intro i
    rw [record_get,add_get,h.2.1]
    simp only [bills,List.map_cons,List.sum_cons]
    ring
  intro i
  rw [record_bill,add_get,h.2.2]

theorem aligned_fold (p : Meter.Grid) (xs : List Item)
    (v : Delta) (u : Aside.Pending) (h : aligned xs v u) :
    aligned [] (xs.foldl (record (Coupon.ready p)) v)
      ((xs.map Item.b).foldl (Aside.add p) u) := by
  induction xs generalizing v u with
  | nil => exact h
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    exact ih _ _ (aligned_add p x xs _ _ h)

theorem advance_eq (s : Delta) (p : Meter.Grid) (h : valid s) :
    valid (advance s p) ∧
    parcels (advance s p) = (Aside.assess (parcels s) p).kept.reverse ∧
    ∀ i, (advance s p).sum.get i = (Aside.assess (parcels s) p).sum.get i := by
  have e (i : Axis) : Aside.empty.sum.get i = 0 := by
    change TinyNative.Delta.entry (if i.2.1 then Quick.empty else Quick.empty) i = 0
    rw [ite_self,empty_cell]
  let a : Delta := ⟨s.sum,[]⟩
  let b := s.kept.foldl (record (Coupon.ready p)) a
  have ha : aligned s.kept a Aside.empty :=
    ⟨rfl,fun i => by rw [e,zero_add]; exact h i,fun i => e i⟩
  have hb : aligned [] b (Aside.assess (parcels s) p) := aligned_fold p s.kept _ _ ha
  have hz : ∀ i, b.sum.get i = (Aside.assess (parcels s) p).sum.get i := by
    intro i
    simpa only [bills,List.map_nil,List.sum_nil,add_zero] using hb.2.1 i
  change valid ⟨b.sum,b.kept.reverse⟩ ∧ parcels ⟨b.sum,b.kept.reverse⟩ = _ ∧ _
  refine ⟨?_,?_,hz⟩
  · intro i
    change b.sum.get i = bills i b.kept.reverse
    rw [hz,hb.2.2]
    simp [bills]
  change b.kept.reverse.map Item.b = _
  rw [List.map_reverse,hb.1.symm]
  rfl

theorem valid_step {s : Delta} (h : valid s) (p : Axis → ℚ) : valid (step s p).2 :=
  (advance_eq s _ h).1

theorem step_eq {s : Delta} (h : valid s) (p : Axis → ℚ) :
    ((step s p).1,parcels (step s p).2) = Aside.step (parcels s) p := by
  have a := (advance_eq s (Meter.series p) h).2
  simp only [step,Aside.step,a.1,a.2]

end N18.Radial.TinyNative.Delta.Meridian.Recall
