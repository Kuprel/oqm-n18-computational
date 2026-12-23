import N18.Radial.ChartMidDocket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace First

def directTrial :=
  let x := Shelf.arc edges.a edges.b
  let y := Shelf.arc edges.c edges.d
  let U := focus w
  let R := Shelf.tickets (Shelf.guide Shelf.labels 0) (fun _ => pick)
  let A := Fast.at4 (Docket.take U x y R) (true,true)
  let h := Shelf.limits U.field x (Shelf.limitsFor U.field x y) (true,true) pick
  let B := data
  decide (∀ i j, get9 A i j = get9 B i j) &&
    decide (h.low = 127844962011298534 ∧ h.high = 129087659942466320)

theorem directTrial_ok : directTrial := by native_decide

end First

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
