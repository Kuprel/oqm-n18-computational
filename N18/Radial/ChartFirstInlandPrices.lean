import N18.Radial.ChartFirstInlandLimits

namespace N18.Radial.TinyNative.Delta.Quick.Bounds

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxHeartbeats 600000

theorem budget_pair (i j v w : ℤ) :
    budget [(i,v),(j,w)] =
    let a := min (min (100*cube) v) w
    min (radix * max (max 0 v) w) (radix*a+(i*(v-a)+j*(w-a))) := by
  simp [budget]

theorem bound_le {u v w : ℤ} (m n : ℤ) (hu : 0 ≤ u) (hv : v ≤ u*sq)
    (hw : w ≤ u*sq) : upDiv (budget [(m,v),(n,w)]) cube ≤ u := by
  apply rounded_le
  rw [budget_pair]
  have hs : 0 ≤ sq := mul_nonneg radix_pos.le radix_pos.le
  have ht := max_le (max_le (mul_nonneg hu hs) hv) hw
  apply min_le_of_left_le
  calc
    _ ≤ radix*(u*sq) := mul_le_mul_of_nonneg_left ht radix_pos.le
    _ = _ := by unfold cube; ring

theorem bound_ge {u v w m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hu : u ≤ 100*radix)
    (hv : u*sq ≤ v) (hw : u*sq ≤ w) : u ≤ upDiv (budget [(m,v),(n,w)]) cube := by
  apply rounded_ge
  rw [budget_pair]
  let a := min (min (100*cube) v) w
  have hs : 0 ≤ sq := mul_nonneg radix_pos.le radix_pos.le
  have ha : u*sq ≤ a := by
    refine le_min (le_min ?_ hv) hw
    calc
      _ ≤ 100*radix*sq := mul_le_mul_of_nonneg_right hu hs
      _ = _ := by unfold cube; ring
  have coeff : 0 ≤ m*(v-a)+n*(w-a) :=
    add_nonneg (mul_nonneg hm (sub_nonneg.mpr ((min_le_left _ _).trans (min_le_right _ _))))
      (mul_nonneg hn (sub_nonneg.mpr (min_le_right _ _)))
  rw [show u*cube = radix*(u*sq) by unfold cube; ring]
  apply le_min
  · exact mul_le_mul_of_nonneg_left
      (hv.trans ((le_max_right _ _).trans (le_max_left _ _))) radix_pos.le
  exact (mul_le_mul_of_nonneg_left ha radix_pos.le).trans (le_add_of_nonneg_right coeff)

theorem table_get (p : Prices) (i : Key) : (table p).get i = limits (p.get i) := by
  simp [table,Vector.get,Fin.cast]

theorem pair_upper (p : Prices) (b : Clip) {i j : Key × ℤ}
    (h : b.k.caps = [i,j]) :
    Rolling.upper b.k (Slopes.book p) =
      upDiv (budget [(i.2,price b.k.x b.k.y (p.get i.1)),
        (j.2,price b.k.x b.k.y (p.get j.1))]) cube := by
  rw [Rolling.upper_eq,Slopes.upper_eq,Basis.upper,h]
  rfl

end N18.Radial.TinyNative.Delta.Quick.Bounds
