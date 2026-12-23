import N18.Radial.ChartTinyDeltaMoorPrice

namespace N18.Radial.TinyNative.Delta.Moor
open Quick Current N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Port (Line)

set_option maxHeartbeats 500000

def good (d : ℕ) : Batch → Prop
  | .one _ => True
  | .many _ _ ps t => Valid d ps t

def subtotal (d : ℕ) (m : Index ℤ) (i k : Key) (ps : List Piece) (j : Fin 3) :=
  (ps.map fun p => Port.pair d (100*Current.unit d) p.part p.left
    ((Port.book m).get i) p.right ((Port.book m).get k) j).sum

def total (d : ℕ) (m : Index ℤ) : Batch → ℤ
  | .one p => Current.part d m p
  | .many i k ps _ =>
      subtotal d m i k ps 0 + subtotal d m i k ps 1 + subtotal d m i k ps 2

theorem add_eq (d : ℕ) (m : Index ℤ) (v : ℤ) (b : Batch) (h : good d b) :
    add d (100*Current.unit d) m (Port.book m) v b = v+total d m b := by
  cases b with
  | one p => exact Port.add_eq _ _ _ _
  | many i k ps t =>
    change Valid d ps t at h
    simp only [add,priceAt_eq _ _ _ _ h,total,subtotal]

theorem sum_eq (d : ℕ) (m : Index ℤ) (bs : List Batch) (a : ℤ)
    (h : ∀ b ∈ bs, good d b) :
    bs.foldl (add d (100*Current.unit d) m (Port.book m)) a =
      a+(bs.map (total d m)).sum := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,add_eq _ _ _ _ (h b List.mem_cons_self),ih _ (fun t ht =>
      h t (List.mem_cons_of_mem _ ht)),List.map_cons,List.sum_cons,add_assoc]

theorem total_cons {d : ℕ} (m : Index ℤ) {p : Piece} {i k : Key} (ps : List Piece) (t u : Tile)
    (h : p.part.caps = [(i,p.left),(k,p.right)]) :
    total d m (.many i k (p::ps) t) = Current.part d m p.part + total d m (.many i k ps u) := by
  simp only [total,subtotal,List.map_cons,List.sum_cons,Port.pair_eq _ _ _ _ h,
    Current.part,show List.finRange 3 = [0,1,2] from by decide,List.map_nil,List.sum_nil]
  abel

theorem total_one {d : ℕ} (m : Index ℤ) {p : Piece} {i k : Key} (t : Tile)
    (h : p.part.caps = [(i,p.left),(k,p.right)]) :
    total d m (.many i k [p] t) = Current.part d m p.part := by
  rw [total_cons m [] t t h]
  simp [total,subtotal]

end N18.Radial.TinyNative.Delta.Moor
