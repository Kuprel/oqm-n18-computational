import N18.Radial.ChartTinyDeltaMoorPiece

namespace N18.Radial.TinyNative.Delta.Moor
open Quick Current N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Port (Line)

set_option maxHeartbeats 500000

def inside (d : ℕ) (p : Piece) := 0 ≤ p.left ∧ p.left ≤ d ∧ 0 ≤ p.right ∧ p.right ≤ d

structure Valid (d : ℕ) (ps : List Piece) (t : Tile) : Prop where
  span : ∀ p ∈ ps, t.lo ≤ p.lo ∧ p.hi ≤ t.hi
  box : t.good = true → ∀ p ∈ ps, inside d p
  total : ∀ j f g s, (t.knots.get j).pay d f g s =
    (ps.map fun p => (p.knot j).pay d f g s).sum

theorem start_valid (d : ℕ) : Valid d [] start := by
  refine ⟨by simp, by simp, ?_⟩
  intro j f g s
  simp [start,Vector.get,Knot.pay_zero]

theorem push_valid {d : ℕ} {ps : List Piece} {t : Tile}
    (h : Valid d ps t) (p : Piece) : Valid d (p::ps) (push d t p) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · exact ⟨min_le_right _ _,le_max_right _ _⟩
    have hh := h.span y h'
    exact ⟨(min_le_left _ _).trans hh.1,hh.2.trans (le_max_left _ _)⟩
  · intro hg y hy
    simp only [push,Bool.and_eq_true,decide_eq_true_eq] at hg
    rcases List.mem_cons.mp hy with rfl|h'
    · exact hg.2
    exact h.box hg.1 y h'
  · intro j f g s
    simp only [push,get_ofFn,Knot.pay_add,h.total,List.map_cons,List.sum_cons]
    exact add_comm _ _

theorem price_span {t : Tile} {p : Piece} (f : Line) (h : t.lo ≤ p.lo ∧ p.hi ≤ t.hi) :
    low t f ≤ Port.price p.part.y f ∧ Port.price p.part.y f ≤ high t f := by
  have hj : p.lo ≤ p.hi := (min_le_left _ _).trans (le_max_left _ _)
  have h₀ := h.1.trans hj
  have h₁ := hj.trans h.2
  simp only [low,high,price_eq]
  split
  · next hn =>
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonpos_right h₁ hn.le),
      add_le_add le_rfl (mul_le_mul_of_nonpos_right h.1 hn.le)⟩
  next hn =>
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ (le_of_not_gt hn)),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h.2 (le_of_not_gt hn))⟩

theorem fold_total {α : Type} (ps : List α) (a : ℤ) (F : α → ℤ) :
    ps.foldl (fun v p => v+F p) a = a+(ps.map F).sum := by
  induction ps generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

end N18.Radial.TinyNative.Delta.Moor
