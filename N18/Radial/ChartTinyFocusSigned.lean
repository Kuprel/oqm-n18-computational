import N18.Radial.ChartTinyFocusFixed
import N18.Radial.ChartTinyDeltaCurrentBounds
import N18.Radial.ChartTinyArchDirect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Quick TinyNative.Delta.Shifted
open TinyNative.Delta.Shifted.Meter Arch.Fleet
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

namespace Details

def values (p : Meter.Grid) (i : Axis) := rat (p.get i)

theorem factor_pos : 0 < (Current.unit radix.toNat:ℚ) := by
  unfold Current.unit
  rw [Int.toNat_of_nonneg radix_pos.le]
  push_cast
  exact mul_pos (mul_pos (by norm_num) radix_q) radix_q

theorem unit_pos : 0 < (Meter.unit:ℚ) := by
  unfold Meter.unit Current.unit
  rw [Int.toNat_of_nonneg cube_pos.le]
  push_cast
  exact mul_pos (mul_pos (by norm_num) cube_q) radix_q

theorem signed_eq (p : Meter.Grid) (k : Fin 22) (z : Fast.Word) (j : Fin 3) :
    ((Meter.signed z p k).get j:ℚ) =
      (Shifted.faces (values p) z k).get j * Current.unit radix.toNat := by
  simp only [Meter.signed,Shifted.faces,Pole.Native.get_ofFn]
  have hd : (radix.toNat:ℚ) = radix := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg radix_pos.le]
  have h (i : Axis) : (p.get i:ℚ) = values p i * radix.toNat := by
    rw [hd,values,rat,← show radix = Fast.Word.unit by rfl,div_mul_cancel₀ _ radix_q.ne']
  exact Current.roof_eq (hd.symm ▸ radix_q) (h _) (h _) z

theorem pair_eq (p : Meter.Grid) (k : Fin 22) (z : Fast.Word) (x y : ℤ) :
    (Quick.pair x y (Meter.signed z p k):ℚ) =
      atPair (rat x) (rat y) (Shifted.faces (values p) z k) * Meter.unit := by
  simp only [Quick.pair,atPair,rat,← show radix = Fast.Word.unit by rfl,
    Meter.unit,Current.unit,Int.toNat_of_nonneg cube_pos.le]
  push_cast
  simp only [signed_eq,Current.unit,Int.toNat_of_nonneg radix_pos.le,Quick.cube,Quick.sq]
  push_cast
  have h := radix_q.ne'
  field_simp

theorem price_eq (p : Meter.Grid) (k : Fin 22) (z : Fast.Word) (x y : ℤ) :
    (Quick.price x y (Meter.signed z p k):ℚ) =
      (Weights.mk (rat x) (rat y)).price (Shifted.faces (values p) z k) * Meter.unit := by
  simp only [Quick.price,Weights.price,Int.cast_max,pair_eq,max_mul_of_nonneg _ _ unit_pos.le]

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
