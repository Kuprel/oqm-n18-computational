import N18.Radial.ChartMidMeridianCouponLimit

namespace N18.Radial.TinyNative.Delta.Meridian.Coupon
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem width_eq (p : Meter.Grid) (b : Meter.Bucket) :
    width (ready p) b = Meter.bucketWidth p b := by
  have e (k : Key) : (ready p).bounds.get k = edge p k := by
    simp only [ready,get_ofFn]
  rw [width]
  split
  · next i j h =>
    simp only [e,pair_eq p b.price h,Meter.bucketWidth]
    split
    · next ok =>
      obtain ⟨hx,lx,hl,hu⟩ := ok
      split
      · next h₁ =>
        obtain ⟨hi,hj,hr,hs⟩ := h₁
        exact (full b.cut (due_ge p b.price h hx lx hl hu hi hj) hr hs).symm
      split
      · next h₂ =>
        obtain ⟨hy,ly,hlo,hs⟩ := h₂
        exact (empty b.cut (due_le p b.price h hx lx hy ly hl hu)
          ((high_nn ..).trans (le_max_left ..)) hlo hs).symm
      rfl
    rfl
  exact Bill.width_eq p b

theorem add_eq (p : Meter.Grid) : add (ready p) = Aside.add p := by
  funext v b
  simp only [add,Aside.add,width_eq,Bill.post_eq]

theorem step_eq (bs : List Meter.Bucket) (p : Axis → ℚ) :
    step bs p = Aside.step bs p := by
  simp only [step,Aside.step,assess,Aside.assess,add_eq]

end N18.Radial.TinyNative.Delta.Meridian.Coupon
