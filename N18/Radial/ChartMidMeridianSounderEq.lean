import N18.Radial.ChartMidMeridianSounder

namespace N18.Radial.TinyNative.Delta.Meridian.Sounder
open Shifted Quick Fast

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem retain {α β} (f : α → β) (g : β → Bool) (xs : List α) :
    (xs.map f).filter g = xs.filterMap (fun x => if !(g (f x)) then none else some (f x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : g (f a) <;> simp [h,ih]

theorem row_eq (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (cs : List Balance.Cell) (s : Fence) :
    row F g r pair cs s = (Sail.panels F g r pair s).filter (check cs) := by
  unfold row
  dsimp only
  split
  · next h =>
    symm
    refine List.filter_eq_nil_iff.mpr ?_
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    intro hk
    unfold check hits at hk
    have hl : (bounds cs s.l).lo ≤ (bounds cs s.l).hi := (of_decide_eq_true hk).1
    omega
  · rw [Sail.panels]
    dsimp only
    rw [retain]
    rfl

theorem make_eq (D : Key → Node) (g : Base) (r : Rates)
    (cs : List Balance.Cell) (ss : List Fence) :
    make D g r cs ss =
    (Sail.cache D g (Sail.build D g r ss [])).main.filter (fun z => check cs z.info) := by
  simp only [make,Sail.cache,Sail.build,List.filter_map,List.filter_flatMap,
    Function.comp_def,Sail.pack,funext (row_eq (Outline.family D) g r (Forge.sheets r g) cs)]

end N18.Radial.TinyNative.Delta.Meridian.Sounder
