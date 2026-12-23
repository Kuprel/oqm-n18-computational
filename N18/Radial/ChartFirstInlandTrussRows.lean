import N18.Radial.ChartFirstInlandTrussPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers

open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace Truss
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

open Tiny.Arch.Tide (Ready)

variable (fan : Fan) (C : Belt) (credit : Values) (qs : List Tack.Choice)

def scan (b : ℚ) (x : Ready) (A B : Cells) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && swift fan bundle (C.slab a s.stop) y x.left x.right A B credit s.steps s.turns qs) &&
      scan b x A B bundle s.stop ss

def solves (a b : ℚ) (ss : List RunRow) :=
  let x := Tiny.Arch.Tide.prepare C
  let r := (Crosswind.cache C).2
  scan fan C credit qs b x r.low.read r.high.read (PairedRates.prepare x.x.desk.rates) a ss

theorem cons (a b : ℚ) (s : RunRow) (ss : List RunRow) :
    solves fan C credit qs a b (s::ss) =
      (found fan (C.slab a s.stop) credit qs s.path s.steps s.turns &&
        solves fan C credit qs s.stop b ss) := by
  simp only [solves,Tiny.Arch.Tide.prepare_eq,scan,swift_eq,Crosswind.cache_low,Crosswind.cache_high]
  rfl

theorem nil (a b : ℚ) :
    solves fan C credit qs a b [] = decide (b ≤ a) := by
  simp only [solves,scan]

end Truss

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball
