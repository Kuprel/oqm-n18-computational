import N18.Radial.ChartMidTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace First

def B : Block 88 45 := fun i j =>
  if j = 0 then (if i.val % 4 = 0 then 7*priceUnit/8 else 0)
  else if j.val = i.val % 44 + 1 then priceUnit/32 else 0

def ticket := Ticket.issue (strip.board false B) (Limit.joint strip edges)
  edges sample false (priceUnit/16)

theorem ticket_value : ticket =
    ⟨35184372088840,138737065991350,1099511627776,1072074033328,false⟩ := by native_decide

theorem charge : Prices w (points false (shellReal B)) strip.straight strip.positive
    pane.region (ticket.quad strip data) :=
  reliable.charge good full inside valid false B false
    (show 0 < priceUnit/16 by decide)

end First

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
