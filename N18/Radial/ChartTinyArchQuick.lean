import N18.Radial.ChartTinyArchPaid
import N18.Radial.ChartTinyDeltaQuick

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem radix_pos : 0 < radix := by decide
theorem cube_pos : 0 < cube := mul_pos (mul_pos radix_pos radix_pos) radix_pos
theorem radix_q : (0:ℚ) < radix := by exact_mod_cast radix_pos
theorem cube_q : (0:ℚ) < cube := by exact_mod_cast cube_pos
theorem radix_r : (0:ℝ) < radix := by exact_mod_cast radix_pos

theorem radix_one : rat radix = 1 := div_self radix_q.ne'
theorem down_le (x : ℚ) : rat (Quick.down x) ≤ x :=
  (div_le_iff₀ radix_q).mpr (Int.floor_le _)

theorem le_up (x : ℚ) : x ≤ rat (Quick.up x) := by
  rw [Quick.up,rat,Int.cast_neg,neg_div]
  exact le_neg.mpr (down_le _)

theorem upDiv_ge (x : ℤ) {n : ℤ} (hn : 0 < n) : x ≤ upDiv x n * n := by
  rw [upDiv,neg_mul]
  exact le_neg.mpr (Int.ediv_mul_le _ hn.ne')

theorem rat_mono {x y : ℤ} (h : x ≤ y) : rat x ≤ rat y :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) radix_q.le

theorem rat_cast (x : ℤ) : (rat x:ℝ) = (x:ℝ)/radix := by simp [rat,radix]

def labels (p : Prices) : Values := create fun i => rat (TinyNative.Delta.entry p i)

theorem asking (p : Values) (i : Axis) : vector p i ≤ vector (labels (Quick.ask p)) i := by
  rw [labels,vector_create,entry_face,Quick.ask,entry_create,entry_face]
  exact Rat.cast_le.mpr (le_up _)

theorem labels_at (p : Prices) (j : KeyId) (i : Fin 3) :
    ((labels p).get j).get i = rat ((p.get j).get i) := by
  simp [labels,create,Native.get_ofFn,TinyNative.Delta.entry]

def price3 (x : ℤ) : ℚ := x / (cube:ℚ)

theorem pair_eq (x y : ℤ) (p : Prices) (j : KeyId) :
    price3 (Quick.pair x y (p.get j)) = atPair (rat x) (rat y) ((labels p).get j) := by
  simp only [price3,Quick.pair,atPair,labels_at,cube,Quick.sq,rat,← show radix = Fast.Word.unit by rfl]
  push_cast
  have h := radix_q.ne'
  field_simp

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
