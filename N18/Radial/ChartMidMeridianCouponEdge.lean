import N18.Radial.ChartMidMeridianBillProof
import N18.Radial.ChartMidMeridianCoupon
import N18.Radial.ChartFirstInlandPrices

namespace N18.Radial.TinyNative.Delta.Meridian.Coupon
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem isLow (v : Row ℤ) {l : ℤ} (h : l ≤ (Bounds.limits v).lo)
    (j : Fin 3) : l ≤ v.get j := by
  simp only [Bounds.limits,le_min_iff] at h
  fin_cases j
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

theorem isHigh (v : Row ℤ) {l : ℤ} (h : (Bounds.limits v).hi ≤ l)
    (j : Fin 3) : v.get j ≤ l := by
  simp only [Bounds.limits,max_le_iff] at h
  fin_cases j
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

theorem roof_le {z : Word} (hl : -radix ≤ min z.a z.b) (hu : max z.a z.b ≤ radix)
    {a b u : ℤ} (ha : a ≤ u) (hb : b ≤ u) :
    Current.roof z a b ≤ 2*radix*u := by
  let x := if a ≤ b then min z.a z.b else max z.a z.b
  have he : min z.a z.b ≤ max z.a z.b := min_le_max
  have lo : -radix ≤ x := by unfold x; split; exacts [hl,hl.trans he]
  have hi : x ≤ radix := by unfold x; split; exacts [he.trans hu,hu]
  calc
    _ = (radix+x)*a + (radix-x)*b := by unfold Current.roof; dsimp only [x]; ring
    _ ≤ (radix+x)*u + (radix-x)*u := add_le_add
      (mul_le_mul_of_nonneg_left ha (by omega)) (mul_le_mul_of_nonneg_left hb (by omega))
    _ = _ := by ring

theorem roof_ge {z : Word} (hl : -radix ≤ min z.a z.b) (hu : max z.a z.b ≤ radix)
    {a b l : ℤ} (ha : l ≤ a) (hb : l ≤ b) :
    2*radix*l ≤ Current.roof z a b := by
  let x := if a ≤ b then min z.a z.b else max z.a z.b
  have he : min z.a z.b ≤ max z.a z.b := min_le_max
  have lo : -radix ≤ x := by unfold x; split; exacts [hl,hl.trans he]
  have hi : x ≤ radix := by unfold x; split; exacts [he.trans hu,hu]
  calc
    _ = (radix+x)*l + (radix-x)*l := by ring
    _ ≤ (radix+x)*a + (radix-x)*b := add_le_add
      (mul_le_mul_of_nonneg_left ha (by omega)) (mul_le_mul_of_nonneg_left hb (by omega))
    _ = _ := by unfold Current.roof; dsimp only [x]; ring

theorem signed_ge (p : Meter.Grid) (k : Key) {z : Word}
    (hl : -radix ≤ min z.a z.b) (hu : max z.a z.b ≤ radix)
    {l : ℤ} (h : l ≤ (edge p k).lo) (j : Fin 3) :
    2*radix*l ≤ (Meter.signed z p k).get j := by
  simp only [Meter.signed,get_ofFn]
  rw [edge] at h
  exact roof_ge hl hu (isLow _ (le_min_iff.mp h).1 j) (isLow _ (le_min_iff.mp h).2 j)

theorem signed_le (p : Meter.Grid) (k : Key) {z : Word}
    (hl : -radix ≤ min z.a z.b) (hu : max z.a z.b ≤ radix)
    {u : ℤ} (h : (edge p k).hi ≤ u) (j : Fin 3) :
    (Meter.signed z p k).get j ≤ 2*radix*u := by
  simp only [Meter.signed,get_ofFn]
  rw [edge] at h
  exact roof_le hl hu (isHigh _ (max_le_iff.mp h).1 j) (isHigh _ (max_le_iff.mp h).2 j)

end N18.Radial.TinyNative.Delta.Meridian.Coupon
