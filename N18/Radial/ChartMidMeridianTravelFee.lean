import N18.Radial.ChartMidMeridianTravel
import N18.Radial.ChartMidMeridianBasisProof

namespace N18.Radial.TinyNative.Delta.Meridian.Travel
open Shifted Quick Fast
open N18.Radial.TinyNative.Delta.Meridian.Basis (floor_eq rat_eq scaled_rat)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos radix_q)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem rat_mono : Monotone rat := by
  intro i j h
  rw [rat_eq,rat_eq]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) radix_q.le

theorem rat_zero : rat 0 = 0 := by simp [rat_eq]

theorem scale_eq (x : ℚ) : Ticks.scaled x = ⌊x*(radix:ℚ)⌋ := Outline.scaled_eq x

theorem scale_mono : Monotone Ticks.scaled := by
  intro i j h
  rw [scale_eq,scale_eq]
  exact Int.floor_mono (mul_le_mul_of_nonneg_right h radix_q.le)

theorem loPart_eq (l : ℚ) (d u : ℤ) :
    loPart (Ticks.scaled l) d u = Ticks.scaled (max l (rat d / rat u)) := by
  rw [loPart,scale_mono.map_max]
  split
  · next hu =>
    rw [scale_eq (rat d / rat u),rat_eq,rat_eq,← floor_eq _ _ hu]
    congr 2
    rw [Int.cast_mul]
    have h := radix_q.ne'
    field_simp
  rfl

theorem floorPart_eq (d a t : ℤ) :
    floorPart d a t = Ticks.scaled (2*rat d*max 0 (min (rat a) (rat t))) := by
  have e : rat (max 0 (min a t)) = max 0 (min (rat a) (rat t)) := by
    rw [rat_mono.map_max,rat_mono.map_min,rat_zero]
  rw [floorPart,← e,scale_eq,← floor_eq _ _ radix_pos]
  congr 1
  rw [rat_eq,rat_eq,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
  have h := radix_q.ne'
  field_simp

theorem fee_eq (q a : Word) (l u : ℚ) (d : ℤ) (t : Unit → ℤ) :
    fee q a (Ticks.scaled l) (-Ticks.scaled (-u)) d t = Table.fee
      ⟨rat (q.prod a).a,2*rat d*(if 0 < rat d then max 0 (min (rat a.a) (rat (t ()))) else 0),
        max l (rat d/rat q.b)⟩ u := by
  have e : 0 < rat d ↔ 0 < d := by
    rw [rat_eq]
    exact (div_pos_iff_of_pos_right radix_q).trans Int.cast_pos
  by_cases hd : 0 < d <;> simp [fee,Table.fee,e,hd,loPart_eq,floorPart_eq,scaled_rat]
  rw [scale_eq,zero_mul,Int.floor_zero]

end N18.Radial.TinyNative.Delta.Meridian.Travel
