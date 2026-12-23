import N18.Radial.ChartMidBatchRoute
import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidOuterZero

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Generated.OL70000T0

def site : Site := ⟨true,false,70000,0⟩

def mesh := Lattice.design 56000

def req0 : Tape.Request mesh := ⟨1500,9000,1/5100,OuterSample.plans.map Tape.Stage.ofPlan⟩

def requests := [req0]

theorem covered : Tape.complete site requests := by
  simpa only [Tape.complete,requests,req0,site,and_true,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat] using OuterSample.zero

theorem check0 : Site.Check ⟨true,false,70000,0⟩ 1500 9000 (1/5100) := by
  have h : site.Check 1500 9000 (((1/5100):ℚ):ℝ) := covered.1
  simpa only [site, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_add] using h

end Generated.OL70000T0

theorem firstOuterRun : Run true false 1500 9000 70000 5100 [0] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OuterSample.zero
  exact Run.empty

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
