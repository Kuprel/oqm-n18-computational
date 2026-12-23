import N18.Radial.ChartMidMeridianLockerStep

namespace N18.Radial.TinyNative.Delta.Meridian.Locker
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.LatitudeBand.Grid (payKey_get)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem settled_cons (a : Balance.Pair) (z : Note) (zs : List Note) :
    settled a (z :: zs) = (accepts a z.cell).toList ++ settled a zs := by
  rw [settled,List.map_cons,List.filterMap_cons]
  cases h : accepts a z.cell <;> rfl

theorem folded (a : Balance.Pair) (zs : List Note) (w : Work)
    (h : ∀ z ∈ zs, Correct z) (b : balanced zs w) :
    let y := zs.foldl (update (Gate.ready a)) w
    balanced [] y ∧
    (cells y.saved).reverse = (cells w.saved).reverse ++ (settled a zs).map Prod.fst ∧
    ∀ i, total i y =
      total i w + ((settled a zs).map (amount i)).sum - bills i zs := by
  induction zs generalizing w with
  | nil => simp [settled,bills,b]
  | cons z zs ih =>
    have hz := h z (List.mem_cons_self ..)
    have hs := ih _ (fun _ hx => h _ (List.mem_cons_of_mem _ hx)) (advanced a w z zs hz b)
    rw [List.foldl_cons]
    dsimp only at hs ⊢
    refine ⟨hs.1,?_,?_⟩
    · rw [hs.2.1,keys a w z hz,settled_cons,List.map_append,List.reverse_append,List.append_assoc]
      cases g : accepts a z.cell <;> rfl
    intro i
    rw [hs.2.2,update_total a w z hz,settled_cons,List.map_append,List.sum_append,bills_cons]
    ring

theorem finish_fold (a : Balance.Pair) (s : Ledger) (h : Valid s) :
    let y := advance a s
    Valid y.saved ∧
    (cells y.saved).reverse = (settled a s.kept).map Prod.fst ∧
    ∀ i, total i y = ((settled a s.kept).map (amount i)).sum := by
  let w : Work := ⟨⟨s.fixed,[]⟩,empty⟩
  have b : balanced s.kept w := by
    refine ⟨by simp [w],?_⟩
    intro i
    change s.fixed.get i = bills i [] + _
    rw [h.2]; simp [bills]
  obtain ⟨a₀,ha,hb⟩ := folded a s.kept w h.1 b
  refine ⟨⟨a₀.1,?_⟩,?_,?_⟩
  · intro i
    simpa only [advance,w,bills,List.map_nil,List.sum_nil,add_zero] using a₀.2 i
  · exact ha
  intro i
  change total i (s.kept.foldl (update (Gate.ready a)) w) = _
  rw [hb]
  have ht : total i w = bills i s.kept := by simp only [total,w,h.2,empty_get,add_zero]
  rw [ht]
  ring

end N18.Radial.TinyNative.Delta.Meridian.Locker
