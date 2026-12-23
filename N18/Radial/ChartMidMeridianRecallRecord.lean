import N18.Radial.ChartMidMeridianRecallSum

namespace N18.Radial.TinyNative.Delta.Meridian.Recall
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.Details (contribution fold_add)

set_option maxRecDepth 8192
set_option maxHeartbeats 660000

def fresh (p : Meter.Grid) (b : Meter.Bucket) (i : Axis) :=
  prices (Meter.bucketWidth p b) i b.entries

theorem add_price (w : ℤ) (hw : w ≠ 0) (s : Meter.Grid)
    (es : List Meter.Entry) (i : Axis) :
    (es.foldl (Meter.add w) s).get i = s.get i + prices w i es := by
  rw [fold_add]
  have h : cash w i = contribution w i := by funext e; simp [cash,hw]
  rw [prices,h]

theorem add_get (p : Meter.Grid) (z : Aside.Pending) (b : Meter.Bucket) (i : Axis) :
    (Aside.add p z b).sum.get i = z.sum.get i + fresh p b i := by
  by_cases h : Meter.bucketWidth p b = 0
  · simp only [Aside.add,h,↓reduceIte,fresh,prices_zero,add_zero]
  simp only [Aside.add,h,↓reduceIte,fresh]
  exact add_price _ h _ _ _

theorem record_get (p : Meter.Grid) (z : Delta) (x : Item) (i : Axis) :
    (record (Coupon.ready p) z x).sum.get i =
      z.sum.get i + fresh p x.b i - amount i x := by
  let w := Meter.bucketWidth p x.b
  have h : (record (Coupon.ready p) z x).sum = if x.width = w then z.sum
      else if x.width = 0 then x.b.entries.foldl (Bill.post w) z.sum
      else x.b.entries.foldl (post x.width w) z.sum := by
    simp only [record,Coupon.width_eq,w]
    split <;> rfl
  rw [h]
  change _ = z.sum.get i + prices w i x.b.entries - prices x.width i x.b.entries
  by_cases hx : x.width = w
  · rw [if_pos hx,hx,add_sub_cancel_right]
  rw [if_neg hx]
  by_cases hy : x.width = 0
  · have hw : w ≠ 0 := fun e => hx (hy.trans e.symm)
    rw [if_pos hy,hy,prices_zero,sub_zero,Bill.post_eq,add_price _ hw]
  rw [if_neg hy,post_fold]

theorem record_bill (p : Meter.Grid) (z : Delta) (x : Item) (i : Axis) :
    bills i (record (Coupon.ready p) z x).kept =
      bills i z.kept + fresh p x.b i := by
  by_cases h : Meter.bucketWidth p x.b = 0 <;>
    simp [record,Coupon.width_eq,h,fresh,prices_zero,bills,amount,add_comm]

theorem record_keys (p : Meter.Grid) (z : Delta) (u : Aside.Pending) (x : Item)
    (h : parcels z = u.kept) :
    parcels (record (Coupon.ready p) z x) = (Aside.add p u x.b).kept := by
  by_cases hw : Meter.bucketWidth p x.b = 0 <;>
    simp [record,parcels,Aside.add,Coupon.width_eq,hw] at h ⊢ <;> exact h

end N18.Radial.TinyNative.Delta.Meridian.Recall
