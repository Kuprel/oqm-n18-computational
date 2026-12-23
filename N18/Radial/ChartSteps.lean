import N18.Radial.ChartTrig

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Real

def atPart (a b : ℝ) (n j : ℕ) := blend ((j:ℝ)/n) a b

def subdivide (a b : ℤ) (n j : ℕ) : ℤ :=
  let t : ℚ := j / (n:ℚ)
  round ((1-t) * val a + t * val b)

theorem part_ok {a b : ℤ} {x y : ℝ}
    (ha : captures a 1 x) (hb : captures b 1 y) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    captures (subdivide a b n j) 4 (atPart x y n j) := by
  have t : (0:ℝ) ≤ (j:ℝ)/n := by positivity
  have s : 0 ≤ 1-(j:ℝ)/n :=
    sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast hj))
  have h := rounding ((1-(j:ℚ)/n)*val a + ((j:ℚ)/n)*val b)
  change ((subdivide a b n j:ℝ) ≤ _ ∧ _ ≤ (subdivide a b n j:ℝ)+1) at h
  unfold val at h
  push_cast at h
  simp only [add_mul,mul_assoc,div_mul_cancel₀ _ scale_pos.ne'] at h
  simp only [captures,Int.cast_one,Int.cast_ofNat] at ha hb ⊢
  unfold atPart blend
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left ha.1 s,mul_le_mul_of_nonneg_left hb.1 t]
  · linarith only [h.2,mul_le_mul_of_nonneg_left ha.2 s,mul_le_mul_of_nonneg_left hb.2 t]

theorem span_ok {a b : ℤ} {x y : ℝ}
    (ha : captures a 1 x) (hb : captures b 1 y) : captures (b-a) 2 (y-x) := by
  simp only [captures,Int.cast_one,Int.cast_ofNat,Int.cast_sub] at *
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

def gap (a b : ℤ) (n : ℕ) := (Interval.pad (b-a) 2).quo n

theorem gap_ok {a b : ℤ} {x y : ℝ}
    (ha : captures a 1 x) (hb : captures b 1 y) {n : ℕ} (hn : 0 < n) :
    (gap a b n).Holds ((y-x)/n) := by
  have h := (span_ok ha hb).enclose.quo (show 0 < (n:ℤ) by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem zero_ok : captures 0 1 0 := by norm_num [captures]

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball
