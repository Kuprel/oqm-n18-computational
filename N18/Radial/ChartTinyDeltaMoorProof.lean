import N18.Radial.ChartTinyDeltaMoorInsert

namespace N18.Radial.TinyNative.Delta.Moor
open Quick Current N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Port (Line)

set_option maxHeartbeats 500000

theorem bunch_eq (d : ℕ) (m : Index ℤ) (ps : List Slice) (bs : List Batch)
    (h : ∀ b ∈ bs, good d b) :
    (∀ b ∈ ps.foldl (insert d) bs, good d b) ∧
      ((ps.foldl (insert d) bs).map (total d m)).sum =
      (ps.map (Current.part d m)).sum + (bs.map (total d m)).sum := by
  induction ps generalizing bs with
  | nil => exact ⟨h, by simp⟩
  | cons p ps ih =>
    obtain ⟨hv,hr⟩ := insert_eq m p h
    obtain ⟨hx,hs⟩ := ih _ hv
    refine ⟨hx,?_⟩
    rw [List.foldl_cons,hs,hr,List.map_cons,List.sum_cons]
    abel

theorem quote_eq (d : ℕ) (m : Index ℤ) (ps : List Slice) :
    quote d m (bunch d ps) = Port.quote d m ps := by
  obtain ⟨h,s⟩ := bunch_eq d m ps [] (by simp)
  simp only [quote,bunch,sum_eq d m _ _ h,s,List.map_nil,List.sum_nil,
    add_zero,Port.quote,Port.fold_eq]

theorem prepare_eq (U : Cells) (ps : List Vane.Pane) :
    prepare U ps = Port.prepare U ps := by
  simp only [prepare,Port.prepare,choose,Port.choose,quote_eq]

theorem front_eq (x : Wind) (ts : List Sky.Tile) :
    front x ts = Fjord.front x ts := by
  simp only [front,Fjord.front,prepare_eq]

end N18.Radial.TinyNative.Delta.Moor
