import N18.Radial.ChartMidMeridianCrate
import N18.Radial.ChartMidMeridianPactWing

namespace N18.Radial.TinyNative.Delta.Meridian.Crate
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Focus.LatitudeBand.Grid.Side

set_option maxHeartbeats 210000
set_option maxRecDepth 8192

theorem item_eq (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (z : Sprout.Parcel) :
    item H g r pair z = Sprout.item H g r pair z := by
  simp only [item,Sprout.item,Travel.fee_eq,Span.charge,Travel.filled]
  rfl

theorem book_eq (D : Key → Node) (g : Base) (r : Rates) (zs : List Sprout.Parcel) :
    book D g r zs = Sprout.book D g r zs := by
  simp only [book,Sprout.book,funext (item_eq _ _ _ _)]

theorem premium_eq (p : Meter.Grid) (z : Pact.Piece) :
    premium (Bill.ready p) z = Pact.premium (Bill.ready p) z := by
  unfold premium Pact.premium
  dsimp only
  split
  next i j e =>
    rw [Bond.due_eq, ← Coupon.pair_eq p _ e]
    rfl
  rfl

theorem ledger_eq (U : Cells) (zs : List Pact.Piece) :
    ledger U zs = Pact.ledger U zs := by
  have e (i : Axis) : stamp U zs i = Pact.stamp U zs i := by
    simp only [stamp,Pact.stamp,funext (premium_eq _)]
  rw [ledger,Pact.ledger,funext e]

end N18.Radial.TinyNative.Delta.Meridian.Crate
