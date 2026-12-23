import N18.Radial.ChartFirstInlandPunt
import N18.Radial.ChartFirstInlandMastProof

namespace N18.Radial.TinyNative.Delta.Quick.Punt
open N18.Radial.Fast N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem value_eq (v : ℤ) : value v = rat v := Rat.divInt_eq_div ..

theorem point_eq (b : Beam) (l : ℚ) :
    (point b l : ℚ) = b.atY l * ((norm b : ℚ) * l.den) := by
  unfold point Beam.atY norm
  push_cast
  simp only [Ticks.num_eq]
  ring

theorem norm_pos (b : Beam) : 0 < (norm b : ℚ) := by
  have a := b.slope.den_pos
  have c := b.bias.den_pos
  unfold norm
  positivity

def totalAt (b : Beam) (l u : ℚ) :=
  total b (l.num*u.den + u.num*l.den) (2*(l.den:ℤ)*u.den)

theorem total_eq (b : Beam) (l u : ℚ) :
    (totalAt b l u : ℚ) = (b.atY l + b.atY u) * (norm b * ((l.den:ℚ)*u.den)) := by
  unfold totalAt total Beam.atY norm
  push_cast
  simp only [Ticks.num_eq]
  ring

theorem beats_eq (a b : Beam) (l u : ℚ) :
    beats a b l u = true ↔ a.atY l + a.atY u ≤ b.atY l + b.atY u := by
  change decide (totalAt a l u * norm b ≤ totalAt b l u * norm a) = true ↔ _
  rw [decide_eq_true_eq,← Int.cast_le (R := ℚ),Int.cast_mul,Int.cast_mul,total_eq,total_eq]
  have za := norm_pos a
  have zb := norm_pos b
  have zl := l.den_pos
  have zu := u.den_pos
  let m := (norm a:ℚ) * norm b * (l.den * (u.den:ℚ))
  have hm : 0 < m := by unfold m; positivity
  convert mul_le_mul_iff_left₀ hm using 2 <;> unfold m <;> ring

theorem point_nonneg (b : Beam) (l : ℚ) :
    0 ≤ point b l ↔ 0 ≤ b.atY l := by
  have z := norm_pos b
  have t := l.den_pos
  have h : 0 < (norm b:ℚ)*l.den := by positivity
  rw [← Int.cast_le (R := ℚ),Int.cast_zero,point_eq,mul_nonneg_iff_of_pos_right h]

theorem best_eq (a b : Beam) (l u : ℚ) : best a b l u = Beam.best a b l u := by
  have hx : point a l < 0 ↔ a.atY l < 0 := by
    rw [← not_le,← not_le,point_nonneg]
  simp only [best,Beam.best,point_nonneg,hx,beats_eq]

theorem north_eq (l u z₀ z₁ c a b D : ℚ) :
    north l u z₀ z₁ c a b D = Beam.north l u z₀ z₁ c a b D := by
  simp only [north,Beam.north,best_eq]

end N18.Radial.TinyNative.Delta.Quick.Punt
