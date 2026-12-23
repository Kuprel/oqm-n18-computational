import N18.Radial.ChartTinyDeltaMoorBatch

namespace N18.Radial.TinyNative.Delta.Moor
open Quick Current N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Port (Line)

set_option maxHeartbeats 500000

theorem insertPair_eq {d : ℕ} (m : Index ℤ) {i k : Key} {p : Piece} {bs : List Batch}
    (h : ∀ b ∈ bs, good d b) (hc : p.part.caps = [(i,p.left),(k,p.right)]) :
    (∀ b ∈ insertPair d i k p bs, good d b) ∧
      ((insertPair d i k p bs).map (total d m)).sum =
      Current.part d m p.part+(bs.map (total d m)).sum := by
  have hi : good d (.many i k [p] (push d start p)) := push_valid (start_valid d) p
  have base : ∀ xs : List Batch, (∀ b ∈ xs, good d b) →
      (∀ b ∈ .many i k [p] (push d start p) :: xs, good d b) ∧
      ((.many i k [p] (push d start p)::xs).map (total d m)).sum =
      Current.part d m p.part + (xs.map (total d m)).sum := by
    intro xs hx
    exact ⟨List.forall_mem_cons.mpr ⟨hi,hx⟩,
      by rw [List.map_cons,List.sum_cons,total_one m _ hc]⟩
  cases bs with
  | nil => exact base [] h
  | cons b bs =>
    cases b with
    | one q => exact base _ h
    | many j l ps t =>
      rw [insertPair]
      split
      · next e =>
        rcases e with ⟨rfl,rfl⟩
        rcases List.forall_mem_cons.mp h with ⟨hx,hs⟩
        refine ⟨List.forall_mem_cons.mpr ⟨push_valid hx p,hs⟩,?_⟩
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
          total_cons m _ _ t hc,add_assoc]
      exact base _ h

theorem insert_eq {d : ℕ} (m : Index ℤ) {bs : List Batch} (p : Slice)
    (h : ∀ b ∈ bs, good d b) :
    (∀ b ∈ insert d bs p, good d b) ∧
      ((insert d bs p).map (total d m)).sum = Current.part d m p+(bs.map (total d m)).sum := by
  unfold insert
  split
  · next i x k y h' => exact insertPair_eq m (p:=⟨x,y,p⟩) h h'
  exact ⟨List.forall_mem_cons.mpr ⟨trivial,h⟩,by rw [List.map_cons,List.sum_cons,total]⟩

end N18.Radial.TinyNative.Delta.Moor
