import N18.Radial.ChartMidTickPrice
import N18.Radial.ChartMidTicketsProof
import N18.Radial.ChartMidSecantProof

namespace N18.Radial.TinyNative.Delta.Quick.Ticks

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

theorem denominator_pos (v : Row ℚ) : (0 : ℚ) < denominator v := by
  have a := (v.get 0).den_pos
  have b := (v.get 1).den_pos
  have c := (v.get 2).den_pos
  unfold denominator
  positivity

theorem num_eq (a : ℚ) : (a.num:ℚ) = a * a.den :=
  (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp (Rat.num_div_den a)

theorem numerators_eq (v : Row ℚ) (j : Fin 3) :
    ((numerators v).get j : ℚ) = v.get j * denominator v := by
  fin_cases j <;> simp [numerators,denominator,Vector.get,num_eq,- Rat.mul_den_eq_num] <;> ring

theorem decode_mono (v : Row ℚ) : Monotone (decode (denominator v)) := by
  intro x y h
  have d := denominator_pos v
  have r := radix_q
  refine div_le_div_of_nonneg_right (Int.cast_le.mpr h) ?_
  unfold sq
  push_cast
  positivity

theorem pair_eq (v : Row ℚ) (x y : ℤ) :
    decode (denominator v) (pair x y (numerators v)) = atPair (rat x) (rat y) v := by
  have d := (denominator_pos v).ne'
  have r := radix_q.ne'
  simp only [decode,pair,atPair,sq,rat,← show radix = Fast.Word.unit by rfl]
  push_cast
  simp only [numerators_eq]
  field_simp

theorem top_eq (v : Row ℚ) (x y : ℤ) :
    (column v).top x y = (Weights.mk (rat x) (rat y)).price v := by
  simp only [column,Column.top,Slopes.price_eq,price,(decode_mono v).map_max,pair_eq,Weights.price]

theorem exactAt_eq {a : ℚ} {x : ℤ} (h : exactAt a x) : rat x = a := by
  have e : a.num * radix = x*a.den := of_decide_eq_true h
  have f : (a.num:ℚ) * radix = (x:ℚ)*a.den := by exact_mod_cast e
  rw [num_eq,mul_right_comm] at f
  have hd : (a.den:ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hx := mul_right_cancel₀ hd f
  exact (div_eq_iff radix_q.ne').mpr hx.symm

end N18.Radial.TinyNative.Delta.Quick.Ticks
