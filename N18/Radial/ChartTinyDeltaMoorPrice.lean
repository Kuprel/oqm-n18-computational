import N18.Radial.ChartTinyDeltaMoorTile

namespace N18.Radial.TinyNative.Delta.Moor
open Quick Current N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Port (Line)

set_option maxHeartbeats 500000

theorem priceAt_eq {d : ℕ} (e : ℤ) {ps : List Piece} (f g : Row Line) (j : Fin 3)
    {t : Tile} (h : Valid d ps t) :
    priceAt d e ps f g j t =
    (ps.map fun p => Port.pair d e p.part p.left f p.right g j).sum := by
  unfold priceAt
  dsimp only
  split
  · next hg =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    rw [h.total]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hx := h.box hg.1 p hp
    have hf := price_span (f.get j) (h.span p hp)
    have hh := price_span (g.get j) (h.span p hp)
    simp only [Piece.knot_pay,Port.pair,if_true,
      two_formula d (y:=p.right) (hh.2.trans (hg.2.1.trans hf.1)) (hg.2.2.1.trans hh.1)
        (hf.2.trans hg.2.2.2) ⟨hx.1,hx.2.1⟩]
  split
  · next hg =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    rw [h.total]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hy := (h.box hg.1 p hp).2.2
    have hf := price_span (f.get j) (h.span p hp)
    have hh := price_span (g.get j) (h.span p hp)
    simp only [Piece.knot_pay,Port.pair,Bool.false_eq_true,if_false]
    rw [two_swap,two_formula d (hf.2.trans (hg.2.1.trans hh.1))
      (hg.2.2.1.trans hf.1) (hh.2.trans hg.2.2.2) hy]
  rw [fold_total,zero_add]

end N18.Radial.TinyNative.Delta.Moor
