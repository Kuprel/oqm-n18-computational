import N18.Radial.ChartTinyDeltaHaven
import N18.Radial.ChartTinyDeltaMoorProof
import N18.Radial.ChartTinyDeltaBeaconProof

namespace N18.Radial.TinyNative.Delta.Haven
open Quick Current Moor
open Port (Line)
set_option maxHeartbeats 700000

theorem ordered {t : Moor.Tile} {p : Piece} (a b : Line) (h : t.lo ≤ p.lo ∧ p.hi ≤ t.hi)
    (w : 0 ≤ low t ⟨a.offset-b.offset,a.slope-b.slope⟩) :
    Port.price p.part.y b ≤ Port.price p.part.y a := by
  have hj : p.lo ≤ p.hi := (min_le_left _ _).trans (le_max_left _ _)
  let y := if b.slope < 0 then p.lo else p.hi
  have hy : p.lo ≤ y ∧ y ≤ p.hi := by
    unfold y
    split <;> simp [hj]
  have hh : (if a.slope-b.slope < 0 then t.hi else t.lo) * (a.slope-b.slope)
      ≤ y * (a.slope-b.slope) := by
    split
    · next hn => exact mul_le_mul_of_nonpos_right (hy.2.trans h.2) hn.le
    · next hn => exact mul_le_mul_of_nonneg_right (h.1.trans hy.1) (le_of_not_gt hn)
  have hz : y*a.slope ≤ (if a.slope < 0 then p.lo else p.hi)*a.slope := by
    split
    · next hn => exact mul_le_mul_of_nonpos_right hy.1 hn.le
    · next hn => exact mul_le_mul_of_nonneg_right hy.2 (le_of_not_gt hn)
  simp only [low] at w
  rw [price_eq,price_eq]
  change b.offset + y*b.slope ≤ _
  linarith only [w,hh,hz]

theorem crossing_eq {d : ℕ} {e : ℤ} {t : Moor.Tile} (f g : Row Line) (j : Fin 3)
    {ps : List Piece} (h : Valid d ps t)
    (hg : t.good = true ∧ 0 ≤ low t (g.get j) ∧ high t (f.get j) ≤ e ∧
      0 ≤ low t (f.get j) ∧ high t (g.get j) ≤ e) (p : Piece) (hp : p ∈ ps) :
    crossing d (f.get j) (g.get j) j p = Port.pair d e p.part p.left f p.right g j := by
  have hx := h.box hg.1 p hp
  have hf := price_span (f.get j) (h.span p hp)
  have hh := price_span (g.get j) (h.span p hp)
  simp only [crossing,Port.pair]
  split
  · next hb => rw [two_formula d hb (hg.2.1.trans hh.1)
      (hf.2.trans hg.2.2.1) ⟨hx.1,hx.2.1⟩]
  · next hb => rw [two_swap,two_formula d (le_of_not_ge hb) (hg.2.2.2.1.trans hf.1)
      (hh.2.trans hg.2.2.2.2) hx.2.2]

end N18.Radial.TinyNative.Delta.Haven
