import N18.Radial.ChartMidMeridianLockerPrice

namespace N18.Radial.TinyNative.Delta.Meridian.Locker
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.LatitudeBand.Grid (payKey_get)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def accepts (a : Balance.Pair) (z : Balance.Cell) : Option (Balance.Cell × ℚ) :=
  let t := Front.priced a z
  if Front.active t then some t else none

def settled (a : Balance.Pair) (zs : List Note) :=
  (zs.map Note.cell).filterMap (accepts a)

def balanced (zs : List Note) (w : Work) :=
  (∀ z ∈ w.saved.kept, Correct z) ∧
  (∀ i, w.saved.fixed.get i = bills i w.saved.kept + bills i zs)

def total (i : Axis) (w : Work) := w.saved.fixed.get i + w.extra.get i

theorem bills_cons (i : Axis) (z : Note) (zs : List Note) :
    bills i (z :: zs) = charge i z + bills i zs := by
  simp only [bills,List.map_cons,List.sum_cons]

theorem advanced (a : Balance.Pair) (w : Work) (z : Note) (zs : List Note)
    (h : Correct z) (b : balanced (z :: zs) w) :
    balanced zs (update (Gate.ready a) w z) := by
  have byKey (v : Bool) : ∀ x ∈ {z with full:=v} :: w.saved.kept, Correct x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact h
    exact b.1 _ hs
  have y (i : Axis) : w.saved.fixed.get i =
      bills i w.saved.kept + (charge i z + bills i zs) := by rw [b.2,bills_cons]
  unfold update
  dsimp only
  split
  · split
    · refine ⟨byKey true,?_⟩
      intro i
      change (fill z w.saved.fixed).get i = bills i ({z with full:=true} :: _) + _
      rw [fill_get,y,bills_cons]
      change _ = (fullCost i z.cell + _) + _
      ring
    refine ⟨byKey false,?_⟩
    intro i
    change (loose z w.saved.fixed).get i = bills i ({z with full:=false} :: _) + _
    rw [loose_get,y,bills_cons]
    change _ = (0 + _) + _
    ring
  refine ⟨b.1,?_⟩
  intro i
  change (loose z w.saved.fixed).get i = _
  rw [loose_get,y]
  ring

theorem keys (a : Balance.Pair) (w : Work) (z : Note) (h : Correct z) :
    cells (update (Gate.ready a) w z).saved =
      ((accepts a z.cell).toList.map Prod.fst) ++ cells w.saved := by
  unfold Correct at h
  by_cases g : Front.active (z.cell,Balance.ceiling a z.cell) = true
  · simp only [update,h,Gate.ceiling_eq,accepts,Front.priced,cells,g,↓reduceIte]; split <;> rfl
  simp [update,h,Gate.ceiling_eq,accepts,Front.priced,cells,g]

theorem update_total (a : Balance.Pair) (w : Work) (z : Note) (h : Correct z) (i : Axis) :
    total i (update (Gate.ready a) w z) =
    total i w + ((accepts a z.cell).toList.map (amount i)).sum - charge i z := by
  unfold Correct at h
  simp only [update,h,Gate.ceiling_eq,accepts,Front.priced]
  by_cases g : Front.active (z.cell,Balance.ceiling a z.cell) = true
  · simp only [g,↓reduceIte]
    split
    · next e =>
      simp only [total,fill_get,e,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fullCost]
      ring
    simp only [total,loose_get,Wave.post_eq,post_get,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  simp only [g,Bool.false_eq_true,↓reduceIte,total,loose_get,Option.toList_none,List.map_nil,List.sum_nil]
  ring

end N18.Radial.TinyNative.Delta.Meridian.Locker
