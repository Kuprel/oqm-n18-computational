import N18.Radial.ChartFirstInlandBounds
import N18.Radial.ChartMidShortProof

namespace N18.Radial.TinyNative.Delta.Quick.Bounds

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxHeartbeats 600000

theorem mix_nonneg {x y : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (hy : 0 ≤ y) (ly : y ≤ radix) : 0 ≤ radix*(x+y)-2*x*y := by
  rw [show radix*(x+y)-2*x*y = (radix-x)*y + x*(radix-y) by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr lx) hy) (mul_nonneg hx (sub_nonneg.mpr ly))

theorem pair_le {x y m : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (hy : 0 ≤ y) (ly : y ≤ radix) (v : Row Int) (hv : (limits v).hi ≤ m) :
    pair x y v ≤ m*sq := by
  simp only [limits,max_le_iff] at hv
  calc
    _ ≤ (radix-x)*(radix-y)*m + (radix*(x+y)-2*x*y)*m + x*y*m := by
      unfold pair
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hv.2.1 (mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr ly)))
        (mul_le_mul_of_nonneg_left hv.2.2.1 (mix_nonneg hx lx hy ly)))
        (mul_le_mul_of_nonneg_left hv.2.2.2 (mul_nonneg hx hy))
    _ = _ := by unfold sq; ring

theorem price_le {x y m : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (hy : 0 ≤ y) (ly : y ≤ radix) (v : Row Int) (hv : (limits v).hi ≤ m) :
    price x y v ≤ m*sq :=
  max_le (pair_le hx lx hx lx v hv) (max_le (pair_le hx lx hy ly v hv)
    (pair_le hy ly hy ly v hv))

theorem price_ge {x y m : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (v : Row Int) (hv : m ≤ (limits v).lo) : m*sq ≤ price x y v := by
  simp only [limits,le_min_iff] at hv
  apply le_max_of_le_left
  calc
    _ = (radix-x)*(radix-x)*m + (radix*(x+x)-2*x*x)*m + x*x*m := by unfold sq; ring
    _ ≤ pair x x v := by
      unfold pair
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hv.2.1 (mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr lx)))
        (mul_le_mul_of_nonneg_left hv.2.2.1 (mix_nonneg hx lx hx lx)))
        (mul_le_mul_of_nonneg_left hv.2.2.2 (mul_nonneg hx hx))

theorem rounded_le {x y : ℤ} (h : x ≤ y*cube) : upDiv x cube ≤ y := by
  rw [upDiv,neg_le]
  apply (Int.le_ediv_iff_mul_le cube_pos).mpr
  rw [neg_mul]
  exact neg_le_neg h

theorem rounded_ge {x y : ℤ} (h : y*cube ≤ x) : y ≤ upDiv x cube :=
  le_of_mul_le_mul_right (h.trans (upDiv_ge _ cube_pos)) cube_pos

end N18.Radial.TinyNative.Delta.Quick.Bounds
