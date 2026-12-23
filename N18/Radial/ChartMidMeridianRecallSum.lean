import N18.Radial.ChartMidMeridianCouponProof
import N18.Radial.ChartMidMeridianRecall

namespace N18.Radial.TinyNative.Delta.Meridian.Recall
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (paid_cell empty_cell)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.Details (contribution fold_add)

set_option maxRecDepth 8192
set_option maxHeartbeats 660000

def cash (w : ℤ) (i : Axis) (e : Meter.Entry) :=
  if w = 0 then 0 else contribution w i e

def prices (w : ℤ) (i : Axis) (es : List Meter.Entry) := (es.map (cash w i)).sum

def amount (i : Axis) (x : Item) := prices x.width i x.b.entries

def bills (i : Axis) (bs : List Item) := (bs.map (amount i)).sum

def valid (s : Delta) := ∀ i, s.sum.get i = bills i s.kept

def parcels (s : Delta) := s.kept.map Item.b

theorem prices_zero (i : Axis) (es : List Meter.Entry) : prices 0 i es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [prices,cash] at ih ⊢; exact ih

theorem valid_start (bs : List Meter.Bucket) : valid (start bs) := by
  intro i
  have hz : (Index.mk Quick.empty Quick.empty).get i = 0 := by
    change TinyNative.Delta.entry (if i.2.1 then Quick.empty else Quick.empty) i = 0
    rw [ite_self,empty_cell]
  induction bs with
  | nil => exact hz
  | cons b bs ih =>
    simp only [start,bills,List.map_cons,List.sum_cons,amount,prices_zero,zero_add] at ih ⊢
    exact ih

theorem parcels_start (bs : List Meter.Bucket) : parcels (start bs) = bs := by
  simp [parcels,start,Function.comp_def]

theorem move_eq (v w : ℤ) (xs : Prices) (k : Key) (u : Row Meter.Pair) :
    move v w xs k u = pay xs
      (Vector.ofFn fun j => payment w (u.get j) - payment v (u.get j)) (k,1) := by
  simp only [move,pay,get_ofFn,one_mul]

theorem post_get (v w : ℤ) (s : Meter.Grid) (e : Meter.Entry) (i : Axis) :
    (post v w s e).get i = s.get i + (cash w i e - cash v i e) := by
  have h (p : Meter.Grid) : p.get i = TinyNative.Delta.entry (if i.2.1 then p.pos else p.neg) i := rfl
  rw [h,h]
  cases he : i.2.1 <;> by_cases hk : i.1 = e.k <;>
    simp [post,move_eq,paid_cell,get_ofFn,cash,contribution,payment,he,hk]

theorem post_fold (v w : ℤ) (s : Meter.Grid) (es : List Meter.Entry) (i : Axis) :
    (es.foldl (post v w) s).get i = s.get i + prices w i es - prices v i es := by
  induction es generalizing s with
  | nil => simp [prices]
  | cons e es ih =>
    rw [List.foldl_cons,ih,post_get]
    simp only [prices,List.map_cons,List.sum_cons]
    ring

end N18.Radial.TinyNative.Delta.Meridian.Recall
