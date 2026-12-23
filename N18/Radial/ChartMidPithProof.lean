import N18.Radial.ChartMidPith
import N18.Radial.ChartMidForestProof

namespace N18.Radial.Fast.Refine.Latitude.Pith

open Till (Corner Panel scores)

theorem ascend_eq (a b c d : ℤ) : ascend a b c d =
    decide ((a-b).natAbs + (c-d).natAbs ≤ (a-c).natAbs + (b-d).natAbs) := by
  apply Bool.eq_iff_iff.mpr
  rw [ascend]
  split <;> simp only [Bool.or_eq_true,decide_eq_true_eq] <;> omega

theorem axis_eq (q : Panel) (a b : Bool) : axis q a b = Signal.axis q a b := by
  simp only [axis,Signal.axis,ascend_eq]
  cases a && Signal.pos q false <;> cases b && Signal.pos q true <;> rfl

theorem mean_eq (x y : ℤ) : mean x y = Spot.mean x y := by
  rw [mean]
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    rfl
  · rfl

theorem middle_eq (x y : Corner) : middle x y = Till.middle x y := by
  simp only [middle,Till.middle,mean_eq]

theorem line_eq (q : Panel) (a : Bool) : line q a = Till.line q a := by
  simp only [line,Till.line,middle_eq]

theorem bill_eq (a b : Bool) (p : Corner) : bill a b p = Till.bill a b p := by
  cases a <;> cases b <;> simp [bill,charge,Till.bill] <;> omega

end N18.Radial.Fast.Refine.Latitude.Pith
