import N18.Radial.ChartTinyDeltaCurrentScale

namespace N18.Radial.TinyNative.Delta


namespace Current
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_eq get_ofFn)
open Arch.Fleet (radix_q rat_mono)

theorem unit_pos (U : Cells) (ps : List Vane.Pane) : 0 < (unit (base U ps) : ℚ) := by
  have h := base_pos U ps
  have r := radix_q
  rw [unit]
  push_cast
  exact mul_pos (mul_pos (by norm_num) h) r

theorem roof_eq {d : ℕ} (hd : 0 < (d:ℚ))
    {a b : ℤ} {x y : ℚ} (ha : (a:ℚ) = x*d) (hb : (b:ℚ) = y*d) (z : Fast.Word) :
    (roof z a b:ℚ) = Vane.roof z x y * unit d := by
  have e : a ≤ b ↔ x ≤ y := by
    rw [← Int.cast_le (R := ℚ),ha,hb]
    exact mul_le_mul_iff_left₀ hd
  have r := radix_q.ne'
  rw [← Breeze.roof_eq,roof,Breeze.roof,if_congr e rfl rfl,unit]
  simp only [rat,← show radix = Fast.Word.unit by rfl]
  push_cast
  rw [ha,hb]
  field_simp

theorem max_eq {a b : ℤ} {x y k : ℚ} (hk : 0 ≤ k)
    (ha : (a:ℚ) = x*k) (hb : (b:ℚ) = y*k) :
    (↑(max a b):ℚ) = max x y * k := by
  rw [Int.cast_max,ha,hb,max_mul_of_nonneg _ _ hk]

theorem min_eq {a b : ℤ} {x y k : ℚ} (hk : 0 ≤ k)
    (ha : (a:ℚ) = x*k) (hb : (b:ℚ) = y*k) :
    (↑(min a b):ℚ) = min x y * k := by
  rw [Int.cast_min,ha,hb,min_mul_of_nonneg _ _ hk]

end Current
end N18.Radial.TinyNative.Delta
