import N18.Radial.ChartTinyFocusBucketSums
import N18.Radial.ChartTinyFocusExtent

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

theorem decode_mul (x y : ℤ) : decode (x*y) = rat x * rat y := by
  rw [Meter.decode,rat,rat,rat,Int.cast_mul,div_div,div_mul_div_comm]
  rfl

theorem decode_mono : Monotone decode :=
  fun _ _ h => div_le_div_of_nonneg_right (rat_mono h) radix_q.le

theorem decode_zero : decode 0 = 0 := by simp [Meter.decode,rat]

theorem decode_add (x y : ℤ) : decode (x+y) = decode x + decode y := by
  simp [Meter.decode,rat,add_div]

theorem charge_upper (A : MeanPanel) (p : Axis → ℚ) (i : Axis) {w : ℤ}
    (hw : A.length p ≤ rat w) :
    improved A p i ≤ decode (weigh w (Meter.charge A i)) := by
  rw [weigh,decode_mono.map_min,decode_mul,decode_mul,radix_one,one_mul]
  apply min_le_min
  · rw [Panel.amount,Panel.mass,← mul_assoc,mul_comm (rat w)]
    have hm : 0 ≤ A.length p := le_max_left ..
    have hu : Shifted.height A.pane i * A.angle ≤ rat (Meter.charge A i).height :=
      (le_up _).trans (rat_mono (le_max_right ..))
    have hn : 0 ≤ rat (Meter.charge A i).height :=
      rat_zero.ge.trans (rat_mono (le_max_left ..))
    exact mul_le_mul hu hw hm hn
  exact (le_up _).trans (rat_mono (le_max_right ..))

theorem no_charge (A : MeanPanel) (p : Axis → ℚ) (i : Axis)
    (he : Envelope.height A.pane.e.caps i.1 = 0) : improved A p i ≤ 0 := by
  apply (min_le_left ..).trans
  simp [Panel.amount,Shifted.height,he]

theorem key_bound (A : MeanPanel) (p : Axis → ℚ) (i : Axis) {w : ℤ}
    (hw : 0 ≤ w) (hg : A.length p ≤ rat w) :
    improved A p i ≤ decode (A.pane.e.caps.map fun k =>
      if i.1 = k.1 then weigh w (Meter.charge A i) else 0).sum := by
  let n := weigh w (Meter.charge A i)
  have hn : 0 ≤ n := weight_nn w hw A i
  have h (xs : List (Fin 22 × ℚ)) :
      (if Envelope.height xs i.1 = 0 then 0 else n) ≤
        (xs.map fun k => if i.1 = k.1 then n else 0).sum := by
    induction xs with
    | nil => simp [Envelope.height]
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,Envelope.height]
      by_cases h : i.1 = x.1
      · rw [if_pos h,if_pos h.symm]
        have hn' : 0 ≤ (if Envelope.height xs i.1 = 0 then 0 else n) := by split <;> simp [hn]
        exact le_trans (b := n) (by split <;> simp [hn])
          (le_add_of_nonneg_right (hn'.trans ih))
      rw [if_neg h,if_neg (Ne.symm h),zero_add]
      exact ih
  refine le_trans ?_ (decode_mono (h A.pane.e.caps))
  split
  next e => rw [decode_zero]; exact no_charge A p i e
  exact charge_upper A p i hg

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
