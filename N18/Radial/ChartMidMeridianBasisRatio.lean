import N18.Radial.ChartMidMeridianBasis
import N18.Radial.ChartMidMeridianSpanProof

namespace N18.Radial.TinyNative.Delta.Meridian.Basis
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos radix_q)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem rat_eq (x : ℤ) : rat x = (x:ℚ)/radix := rfl

theorem floor_eq (x d : ℤ) (hd : 0 < d) :
    ⌊(x:ℚ)/d⌋ = x/d := by
  have eq : (d.toNat:ℤ) = d := Int.toNat_of_nonneg hd.le
  conv_lhs => rw [← eq,Int.cast_natCast]
  rw [Rat.floor_intCast_div_natCast,eq]

theorem ceil_eq (x d : ℤ) {v : ℚ} (hd : 0 < d) (e : v*radix = (x:ℚ)/d) :
    upDiv x d = Quick.up v := by
  rw [Quick.up,Quick.down,neg_mul,e,← neg_div,← Int.cast_neg]
  change upDiv x d = -⌊((-x:ℤ):ℚ)/d⌋
  rw [floor_eq _ _ hd,upDiv]

theorem clamp_up (x y : ℚ) (hy : 0 ≤ y) :
    max 0 (Quick.up (max 0 x * y)) = max 0 (Quick.up (x*y)) := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  have hz : Quick.up (x*y) ≤ 0 := by
    rw [Quick.up,neg_nonpos,Quick.down]
    exact Int.floor_nonneg.mpr (mul_nonneg (neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg h hy)) radix_q.le)
  rw [max_eq_left h,zero_mul,max_eq_left hz]
  simp [Quick.up,Quick.down]
  change 0 ≤ ⌊(0:ℚ)⌋
  exact Int.floor_nonneg.mpr le_rfl

theorem scaled_rat (x : ℤ) : Ticks.scaled (rat x) = x := by
  rw [Outline.scaled_eq,Quick.down,rat_eq,div_mul_cancel₀ _ radix_q.ne']
  change ⌊(x:ℚ)⌋ = x
  rw [Int.floor_intCast]

theorem side_eq (y : Word) (b : Bool) : Shifted.side y b = (side y b:ℚ)/radix := by
  have h := radix_q.ne'
  cases b <;> simp [side,Shifted.side,rat_eq,add_div,sub_div,h]

theorem shape_eq (x y : ℤ) (j : Fin 3) :
    Shifted.shape ⟨rat x,rat y⟩ j = (shape x y j:ℚ)/(4*radix*radix) := by
  have hr := radix_q
  have h := hr.ne'
  unfold Shifted.shape shape
  simp only [rat_eq]
  split
  · push_cast
    field_simp
    ring
  split
  · push_cast
    have e : Monotone fun q : ℚ => q/(4*radix*radix) :=
      fun _ _ hu => div_le_div_of_nonneg_right hu (by positivity)
    rw [e.map_min]
    congr 1 <;> field_simp
  push_cast
  field_simp
  ring

end N18.Radial.TinyNative.Delta.Meridian.Basis
