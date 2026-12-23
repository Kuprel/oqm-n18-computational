import N18.Radial.ChartLatitudeMeridianWave
import N18.Radial.ChartMidMeridianCaravanProof

namespace N18.Radial.TinyNative.Delta.Meridian.Wave
open Shifted Quick

theorem due_eq (r : Meter.Rate) (p : Meter.Grid) (xs : List Balance.Item) :
    due r (Bill.ready p) xs = Balance.due r p xs := by
  simp only [due,Bill.price_eq,Balance.due,Balance.gross]
  rfl

theorem limit_eq (b : Band) (r : Meter.Rate) (a : Balance.Pair) (t : Balance.Ticket) :
    limit b r (ready a) t = Balance.limit b.low b.high r a t := by
  simp only [limit,ready,due_eq,Balance.limit,Balance.bill]
  rfl

theorem ceiling_eq (a : Balance.Pair) (z : Balance.Cell) :
    ceiling (ready a) z = Balance.ceiling a z := by
  simp only [ceiling,limit_eq,Balance.ceiling]

theorem credit_eq (p : Vane.Pane) (q : Row ℚ) : credit p q = payKey p q := by
  funext v k
  simp only [credit,Table.ceilPair_eq,payKey,portion,Shifted.mean,Shifted.radial]

theorem post_eq : post = Front.post := by
  funext v t
  simp only [post,credit_eq,Front.post,Meridian.collect]

theorem step_eq (pair : Balance.Pair) (zs : List Balance.Cell) :
    step pair zs = Front.step pair zs := by
  simp only [step,Front.step,post_eq,ceiling_eq,Front.priced]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Wave
