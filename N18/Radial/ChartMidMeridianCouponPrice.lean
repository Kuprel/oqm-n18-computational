import N18.Radial.ChartMidMeridianCouponEdge

namespace N18.Radial.TinyNative.Delta.Meridian.Coupon
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem unit_eq : Meter.unit = 2*cube*radix := by
  unfold Meter.unit Current.unit
  rw [Int.toNat_of_nonneg cube_pos.le]

theorem unit_pos : 0 < Meter.unit := by
  rw [unit_eq]
  exact mul_pos (mul_pos (by norm_num) cube_pos) radix_pos

theorem price_ge {x y : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (p : Meter.Grid) (k : Key) {z : Word}
    (hl : -radix ≤ min z.a z.b) (hu : max z.a z.b ≤ radix)
    {l : ℤ} (h : l ≤ (edge p k).lo) :
    2*cube*l ≤ Quick.price x y (Meter.signed z p k) := by
  let m := 2*radix*l
  let v := Meter.signed z p k
  have e : ∀ j, m ≤ v.get j := signed_ge p k hl hu h
  apply le_max_of_le_left
  calc
    _ = (radix-x)*(radix-x)*m + (radix*(x+x)-2*x*x)*m + x*x*m := by
      unfold m cube Quick.sq; ring
    _ ≤ Quick.pair x x v := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (e 0) (mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr lx)))
        (mul_le_mul_of_nonneg_left (e 1) (Bounds.mix_nonneg hx lx hx lx)))
        (mul_le_mul_of_nonneg_left (e 2) (mul_nonneg hx hx))

theorem high_nn (p : Meter.Grid) (k : Key) : 0 ≤ (edge p k).hi :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem low_cap (p : Meter.Grid) (k : Key) : (edge p k).lo ≤ 100*radix :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem price_le {x y : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (hy : 0 ≤ y) (ly : y ≤ radix)
    (p : Meter.Grid) (k : Key) {z : Word}
    (hl : -radix ≤ min z.a z.b) (hu : max z.a z.b ≤ radix)
    {u : ℤ} (h : (edge p k).hi ≤ u) :
    Quick.price x y (Meter.signed z p k) ≤ 2*cube*u := by
  let v := Meter.signed z p k
  have hn := (high_nn p k).trans h
  have hz : 0 ≤ 2*radix*u := mul_nonneg (mul_nonneg (by norm_num) radix_pos.le) hn
  have e := signed_le p k hl hu h
  rw [show 2*cube*u = 2*radix*u*Quick.sq by unfold cube; ring]
  apply Bounds.price_le hx lx hy ly
  exact max_le hz (max_le (e 0) (max_le (e 1) (e 2)))

theorem bill_pair (i j v w : ℤ) :
    Meter.billing [(i,v),(j,w)] =
      let a := min (min (100*Meter.unit) v) w
      min (max (max 0 v) w*radix) (a*radix+(i*(v-a)+j*(w-a))) := by
  simp [Meter.billing]

theorem bill_ge {u v w m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hu : u ≤ 100*radix)
    (hv : 2*cube*u ≤ v) (hw : 2*cube*u ≤ w) :
    u ≤ upDiv (Meter.billing [(m,v),(n,w)]) Meter.unit := by
  apply le_of_mul_le_mul_right _ unit_pos
  refine le_trans ?_ (upDiv_ge _ unit_pos)
  rw [bill_pair]
  let a := min (min (100*Meter.unit) v) w
  have ha : 2*cube*u ≤ a := by
    refine le_min (le_min ?_ hv) hw
    calc
      _ ≤ 2*cube*(100*radix) := mul_le_mul_of_nonneg_left hu
        (mul_nonneg (by norm_num) cube_pos.le)
      _ = _ := by rw [unit_eq]; ring
  have coeff : 0 ≤ m*(v-a)+n*(w-a) :=
    add_nonneg (mul_nonneg hm (sub_nonneg.mpr ((min_le_left _ _).trans (min_le_right _ _))))
      (mul_nonneg hn (sub_nonneg.mpr (min_le_right _ _)))
  rw [show u*Meter.unit = 2*cube*u*radix by rw [unit_eq]; ring]
  apply le_min
  · exact mul_le_mul_of_nonneg_right
      (hv.trans ((le_max_right _ _).trans (le_max_left _ _))) radix_pos.le
  exact (mul_le_mul_of_nonneg_right ha radix_pos.le).trans (le_add_of_nonneg_right coeff)

theorem bill_le {u v w : ℤ} (m n : ℤ) (hu : 0 ≤ u) (hv : v ≤ 2*cube*u)
    (hw : w ≤ 2*cube*u) : upDiv (Meter.billing [(m,v),(n,w)]) Meter.unit ≤ u := by
  rw [upDiv,neg_le]
  apply (Int.le_ediv_iff_mul_le unit_pos).mpr
  rw [neg_mul,neg_le_neg_iff,bill_pair]
  have hs : 0 ≤ 2*cube := mul_nonneg (by norm_num) cube_pos.le
  have ht := max_le (max_le (mul_nonneg hs hu) hv) hw
  apply min_le_of_left_le
  calc
    _ ≤ 2*cube*u*radix := mul_le_mul_of_nonneg_right ht radix_pos.le
    _ = _ := by rw [unit_eq]; ring

end N18.Radial.TinyNative.Delta.Meridian.Coupon
