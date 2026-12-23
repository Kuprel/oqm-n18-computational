import N18.Radial.ChartMidMeridianCouponPrice

namespace N18.Radial.TinyNative.Delta.Meridian.Coupon
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem due_ge (p : Meter.Grid) (r : Meter.Rate) {i j : Key × ℤ} (hc : r.caps = [i,j])
    (hx : 0 ≤ r.x) (lx : r.x ≤ radix)
    (hl : -radix ≤ min r.lon.a r.lon.b) (hu : max r.lon.a r.lon.b ≤ radix)
    (hi : 0 ≤ i.2) (hj : 0 ≤ j.2) :
    min (edge p i.1).lo (edge p j.1).lo ≤ Meter.due r p := by
  simp only [Meter.due,hc,List.map_cons,List.map_nil]
  exact bill_ge hi hj ((min_le_left ..).trans (low_cap ..))
    (price_ge hx lx p i.1 hl hu (min_le_left ..))
    (price_ge hx lx p j.1 hl hu (min_le_right ..))

theorem due_le (p : Meter.Grid) (r : Meter.Rate) {i j : Key × ℤ} (hc : r.caps = [i,j])
    (hx : 0 ≤ r.x) (lx : r.x ≤ radix)
    (hy : 0 ≤ r.y) (ly : r.y ≤ radix)
    (hl : -radix ≤ min r.lon.a r.lon.b) (hu : max r.lon.a r.lon.b ≤ radix) :
    Meter.due r p ≤ max (edge p i.1).hi (edge p j.1).hi := by
  simp only [Meter.due,hc,List.map_cons,List.map_nil]
  exact bill_le _ _ ((high_nn ..).trans (le_max_left ..))
    (price_le hx lx hy ly p i.1 hl hu (le_max_left ..))
    (price_le hx lx hy ly p j.1 hl hu (le_max_right ..))

theorem full (f : Meter.Fee) {l p : ℤ} (h : l ≤ p) (hr : f.rent ≤ l)
    (hs : f.slope ≤ 0 ∨ f.hi*f.slope ≤ l*radix) :
    Meter.width f p = max 0 (f.hi-f.lo) := by
  rw [Meter.width,Meter.extent,if_neg (not_lt.mpr (hr.trans h))]
  split
  · next hm =>
    rw [min_eq_left]
    apply le_of_mul_le_mul_right _ hm
    exact ((hs.resolve_left (not_le.mpr hm)).trans
      (mul_le_mul_of_nonneg_right (h.trans (le_max_right ..)) radix_pos.le)).trans
      (upDiv_ge _ hm)
  rfl

theorem empty (f : Meter.Fee) {u p : ℤ} (h : p ≤ u) (hn : 0 ≤ u)
    (hl : 0 ≤ f.lo) (hs : u < f.rent ∨ (0 < f.slope ∧ u*radix ≤ f.lo*f.slope)) :
    Meter.width f p = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  rw [Meter.extent]
  split
  · exact hl
  next hr =>
    obtain ⟨ha,hb⟩ := hs.resolve_left (not_lt.mpr ((le_of_not_gt hr).trans h))
    rw [if_pos ha]
    apply min_le_of_right_le
    rw [upDiv,neg_le]
    apply (Int.le_ediv_iff_mul_le ha).mpr
    rw [neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (max_le hn h) radix_pos.le).trans hb

theorem pair_eq (p : Meter.Grid) (r : Meter.Rate) {i j : Key × ℤ} (hc : r.caps = [i,j]) :
    pair r (ready p).lines i j = Meter.due r p := by
  simp only [pair,ready,Bill.price_eq,Meter.due,hc,List.map_cons,List.map_nil,bill_pair]

end N18.Radial.TinyNative.Delta.Meridian.Coupon
