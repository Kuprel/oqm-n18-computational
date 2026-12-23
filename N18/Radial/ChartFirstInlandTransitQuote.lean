import N18.Radial.ChartFirstInlandTransit
import N18.Radial.ChartFirstInlandPassageProof
import N18.Radial.ChartMidTickProof

namespace N18.Radial.TinyNative.Delta.Quick.Transit
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem max_right (x y d : ℚ) (hd : 0 ≤ d) :
    max (x*d) (y*d) = max x y * d :=
  ((show Monotone (fun z : ℚ => z*d) from
    fun _ _ h => mul_le_mul_of_nonneg_right h hd).map_max).symm

theorem min_right (x y d : ℚ) (hd : 0 ≤ d) :
    min (x*d) (y*d) = min x y * d :=
  ((show Monotone (fun z : ℚ => z*d) from
    fun _ _ h => mul_le_mul_of_nonneg_right h hd).map_min).symm

theorem quote_eq (u d s : ℤ) (r : ℕ) (x : ℚ)
    (hd : 0 < d) (hr : 0 < r) (h : (s:ℚ) = x * r) :
    quote u d s r = (max 0 x / max (1/1000000000000) ((u:ℚ)/d) * scale).floor := by
  have hq : 0 < (d:ℚ) := by exact_mod_cast hd
  have hs : 0 < (scale:ℚ) := by norm_num [scale]
  have e : ((max d (scale*u)).toNat:ℚ) =
      max (1/1000000000000) ((u:ℚ)/d) * ((scale:ℚ)*d) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (hd.le.trans (le_max_left ..))]
    rw [← max_right _ _ _ (mul_pos hs hq).le]
    push_cast
    congr 1
    · unfold scale
      push_cast
      ring
    · field_simp
  unfold quote
  rw [← Rat.floor_intCast_div_natCast]
  apply congrArg Int.floor
  push_cast
  rw [e,h,show max 0 (x*(r:ℚ)) = max 0 x * r from by
    simpa only [zero_mul] using max_right 0 x _ (Nat.cast_nonneg r)]
  have hr' : (r:ℚ) ≠ 0 := by positivity
  field_simp

theorem ticket_eq (u d : ℤ) (l h f : ℚ) (hd : 0 < d) :
    ticketAt u d l h f = ticket (max 0 l / max (1/1000000000000) ((u:ℚ)/d))
      (max 0 ((1-f)*l + f*h) / max (1/1000000000000) ((u:ℚ)/d)) := by
  dsimp only [ticketAt,ticket]
  have hh := h.den_pos
  have hf := f.den_pos
  have hl := l.den_pos
  rw [quote_eq _ _ _ _ ((1-f)*l + f*h) hd (by positivity),quote_eq _ _ _ _ l hd hl (Ticks.num_eq l)]
  push_cast
  simp only [Ticks.num_eq]
  ring

end N18.Radial.TinyNative.Delta.Quick.Transit
