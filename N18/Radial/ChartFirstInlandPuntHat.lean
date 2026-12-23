import N18.Radial.ChartFirstInlandPuntBeam

namespace N18.Radial.TinyNative.Delta.Quick.Punt
open N18.Radial.Fast N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem le_scaled (i : ℤ) (a : ℚ) : i ≤ Ticks.scaled a ↔ rat i ≤ a := by
  rw [Outline.scaled_eq,down]
  change i ≤ ⌊a*(radix:ℚ)⌋ ↔ rat i ≤ a
  rw [Int.le_floor,rat]
  exact (div_le_iff₀ radix_q).symm

theorem upper_le (i : ℤ) (a : ℚ) : -Ticks.scaled (-a) ≤ i ↔ a ≤ rat i := by
  rw [neg_le,le_scaled,rat,Int.cast_neg,neg_div,neg_le_neg_iff,rat]

theorem between_eq (r : Outline.Ramp) (z : ℤ) :
    Rat.divInt (z*(slope r).top-(slope r).base) (slope r).den =
      (rat z-r.a)*r.slope := by
  have x := r.a.den_pos
  have y := r.slope.den_pos
  have h : 0 < (Word.unit : ℚ) := radix_q
  simp only [slope,Rat.divInt_eq_div,rat,radix]
  push_cast
  simp only [Ticks.num_eq]
  field_simp

theorem height_eq (r : Outline.Ramp) (z : ℤ) :
    height (slope r) z = r.height (rat z) := by
  unfold height
  rw [between_eq]
  by_cases h : r.a < r.b <;> simp only [slope,Outline.Ramp.height,h,↓reduceIte,decide_true,decide_false,Bool.false_eq_true,le_scaled,upper_le,value_eq]

theorem cap_eq (h : Outline.Hat) (l u : ℤ) :
    cap (hat h) l u = h.cap (rat l) (rat u) := by
  simp only [cap,hat,Outline.Hat.cap,le_scaled,upper_le,height_eq]

theorem sample_eq (hs : List Outline.Hat) (l u : ℤ) :
    sample (hs.map hat) l u = Outline.sample hs (rat l) (rat u) := by
  simp only [sample,Outline.sample,List.filterMap_map,Function.comp_def,cap_eq]
  rfl

theorem line_eq (F : Outline.Family) (s b : Bool) :
    line (family F) s b = (Outline.line F s b).map hat := by
  cases s <;> cases b <;> rfl

end N18.Radial.TinyNative.Delta.Quick.Punt
