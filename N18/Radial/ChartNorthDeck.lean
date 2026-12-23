import N18.Radial.ChartNorthRun
import N18.Radial.ChartNorthCover
import N18.Radial.ChartFirstDeficit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Finset Bank Pay Fast.Refine First


def deck (T : Tile) (g : Box.Pair) (a : ℝ) : First.Corners :=
  fun u _ => if g.1 && g.2 then a * sin (chooseSide T.a T.b u) else 0

theorem deck_value {T : Tile} {a : ℝ} (ha : 0 ≤ a)
    {R : Frame} (h : T.owns R) (g : Box.Pair) :
    T.value (deck T g a) R ≤ if g.1 && g.2 then a * Hats.height R else 0 := by
  have s := sin_lower T.lat (T.inside h).1
  rw [T.lat_blend,latitude_eq] at s
  simp only [Tile.value,bilinear,deck,chooseSide,Bool.false_eq_true,if_true,if_false,blend_repeat]
  split
  · unfold blend at *
    linarith only [mul_le_mul_of_nonneg_left s ha]
  simp only [blend_repeat,le_refl]

theorem guarantee_ok {r : Fin 13 → ℕ} {c : ℕ} (v : Fast.Refine.Cell r c)
    {T : Tile} {W : Spacing} (hw : Fits W T)
    {a : ℝ} (ha : 0 ≤ a) {H : Fast.Cache 13 Fast.Word}
    (hH : (H.get v.2.1.1).interval.Holds a) :
    Below (Test.guarantee H v W) (deck T v.1 a) := by
  intro u w
  simp only [Test.guarantee,deck]
  split
  · rw [Fast.save2_ok]
    have k : 0 ≤ sin (chooseSide T.a T.b u) := by
      cases u
      · exact (T.lat.sub (x := T.a) ⟨le_rfl,T.lat.ord⟩).1.nn
      · exact T.lat.nn
    rw [Fast.Word.a_ok,Fast.Word.prod_ok]
    have e := (hH.mul (hw.ends u).1).1
    by_cases s : 0 ≤ ((H.get v.2.1.1).interval.mul (W.ends.get u).z.interval).a
    · rw [max_eq_right s]
      exact e
    rw [max_eq_left (le_of_not_ge s),Fixed.real_zero]
    exact mul_nonneg ha k
  cases u <;> exact Fixed.real_zero.le

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
