import N18.Radial.ChartMidMeridianGate
import N18.Radial.ChartMidMeridianRecallLoopProof

namespace N18.Radial.TinyNative.Delta.Meridian.Gate
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge lo hi lo_le rat_mono le_up)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem low_cap {a x : ℤ} (xs : List (ℤ × ℤ)) (h : a ≤ x)
    (hs : ∀ z ∈ xs, a ≤ z.2) : a ≤ lo xs x := by
  induction xs generalizing x with
  | nil => exact h
  | cons z zs ih =>
    exact ih (le_min h (hs z (List.mem_cons_self ..)))
      (fun k hk => hs k (List.mem_cons_of_mem _ hk))

theorem high_cap {a x : ℤ} (xs : List (ℤ × ℤ)) (h : a ≤ x) : a ≤ hi xs x := by
  induction xs generalizing x with
  | nil => exact h
  | cons z zs ih => exact ih (h.trans (le_max_left ..))

theorem premium {a : ℤ} (xs : List (ℤ × ℤ)) (hc : a ≤ 100*Meter.unit)
    (hn : xs ≠ []) (hs : ∀ z ∈ xs, 0 ≤ z.1 ∧ a ≤ z.2) :
    a*radix ≤ Meter.billing xs := by
  let l := lo xs (100*Meter.unit)
  have hl : a ≤ l := low_cap xs hc (fun z hz => (hs _ hz).2)
  have hu : a ≤ hi xs 0 := by
    cases xs with
    | nil => contradiction
    | cons z zs =>
      exact high_cap zs ((hs z (List.mem_cons_self ..)).2.trans (le_max_right ..))
  have he : 0 ≤ (xs.map fun z => z.1*(z.2-l)).sum := by
    apply List.sum_nonneg
    intro n hn
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
    exact mul_nonneg (hs z hz).1 (sub_nonneg.mpr (lo_le hz _))
  exact le_min (mul_le_mul_of_nonneg_right hu radix_pos.le)
    ((mul_le_mul_of_nonneg_right hl radix_pos.le).trans (le_add_of_nonneg_right he))

theorem cheap {x : ℚ} (xs : List (ℤ × ℤ)) (hc : Quick.up x*(2*cube) ≤ 100*Meter.unit)
    (hn : xs ≠ []) (hs : ∀ z ∈ xs, 0 ≤ z.1 ∧ Quick.up x*(2*cube) ≤ z.2) :
    x ≤ rat (upDiv (Meter.billing xs) Meter.unit) := by
  apply (le_up _).trans
  apply rat_mono
  apply le_of_mul_le_mul_right _ Coupon.unit_pos
  refine le_trans ?_ (upDiv_ge _ Coupon.unit_pos)
  rw [Coupon.unit_eq,← mul_assoc]
  exact premium xs hc hn hs

theorem meet {r : Meter.Rate} (p : Meter.Grid)
    (hx : 0 ≤ r.x) (lx : r.x ≤ radix)
    (hl : -radix ≤ min r.lon.a r.lon.b) (hu : max r.lon.a r.lon.b ≤ radix)
    (x : ℤ) (i : Balance.Item)
    (h : upDiv (x+i.offset) (2*cube) ≤ (Coupon.edge p i.key).lo) :
    x ≤ (Balance.line r p i).2 := by
  have e := Coupon.price_ge (y:=r.y) hx lx p i.key hl hu h
  rw [Balance.line]
  apply le_sub_iff_add_le.mpr
  rw [mul_comm] at e
  exact (upDiv_ge _ (mul_pos (by norm_num) cube_pos)).trans e

end N18.Radial.TinyNative.Delta.Meridian.Gate
