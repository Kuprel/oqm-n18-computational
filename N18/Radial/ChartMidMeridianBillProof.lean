import N18.Radial.ChartMidMeridianBill
import N18.Radial.ChartMidMeridianAsideBound

namespace N18.Radial.TinyNative.Delta.Meridian.Bill
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem roof_eq (z : Word) (a b : ℤ) :
    roof (min z.a z.b) (max z.a z.b) (link a b) = Current.roof z a b := by
  simp only [roof,link,Current.roof,sub_nonpos]

theorem ready_eq (z : Word) (p : Meter.Grid) (k : Key) (j : Fin 3) :
    roof (min z.a z.b) (max z.a z.b) (((ready p).get k).get j) =
      (Meter.signed z p k).get j := by
  simp only [ready,get_ofFn,coeff,roof_eq,Meter.signed]

theorem amount_eq (x y : ℤ) (v : Row ℤ) :
    amount x y (v.get 0) (v.get 1) (v.get 2) = Quick.price x y v := by
  simp only [amount,Quick.price,Quick.pair]
  apply congrArg₂ max
  · ring
  apply congrArg₂ max <;> ring

theorem price_eq (x y : ℤ) (z : Word) (p : Meter.Grid) (k : Key) :
    price x y z (ready p) k = Quick.price x y (Meter.signed z p k) := by
  simp only [price,ready_eq,amount_eq]

theorem width_eq (p : Meter.Grid) (b : Meter.Bucket) :
    width (ready p) b = Meter.bucketWidth p b := by
  simp only [width,Meter.bucketWidth,due,Meter.due,price_eq]

theorem post_eq (w : ℤ) : post w = Meter.add w := by
  funext s e
  simp only [post,Meter.add,push,Quick.pay,get_ofFn,one_mul]

theorem add_eq (p : Meter.Grid) : add (ready p) = Aside.add p := by
  funext v b
  simp only [add,Aside.add,width_eq,post_eq]

theorem step_eq (bs : List Meter.Bucket) (p : Axis → ℚ) :
    step bs p = Aside.step bs p := by
  simp only [step,Aside.step,assess,Aside.assess,add_eq]

end N18.Radial.TinyNative.Delta.Meridian.Bill
