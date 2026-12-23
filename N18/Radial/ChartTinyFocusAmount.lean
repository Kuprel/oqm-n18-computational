import N18.Radial.ChartTinyFocusBill
import N18.Radial.ChartTinyFocusStrip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

variable {Q : Scenario} {r : TinyNative.Delta.Rates} {v : Axis → ℝ}

def estimate (B : Patch) (g : Base) (r : TinyNative.Delta.Rates) :=
  Shifted.panel Pole.Native.table g r B.cell B.F.n

theorem angle_span (B : Patch) (g : Base) (r : TinyNative.Delta.Rates) :
    ((B.estimate g r).angle:ℝ) = B.slab.β-B.slab.α := by
  simp only [estimate,Shifted.panel,slab,panel,Panel.sector,Dyadic.grid]
  push_cast
  rw [add_div]
  ring

theorem quote_le (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T)
    (r : TinyNative.Delta.Rates) (p : Axis → ℚ) :
    bill mark (fun i => (p i:ℝ)) x ≤ ((B.estimate g r).quote p:ℝ) := by
  refine (congrArg (bill mark (fun i => (p i:ℝ))) hx.1.1).trans_le ?_
  exact (bound h hg hx).bill_le hx.2.1 p

theorem mark_le (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) (i : Axis) :
    mark i x ≤ (Shifted.height (B.pane g) i:ℝ) :=
  (congrArg (mark i) hx.1.1).trans_le ((bound h hg hx).mark_le hx.2.1 i)

theorem charges (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hv : ∀ i, Tiny.partner i → v i = 0) (p : Axis → ℚ) :
    Charges (sublevel (B.slab.points Q.T) (Q.residual v) (fun i => (p i:ℝ)))
      (fun i => ((B.estimate g r).amount p i:ℝ)) := by
  intro i
  have hn : 0 ≤ (Shifted.height (B.pane g) i:ℝ) := by
    rw [Shifted.height,Rat.cast_max,Rat.cast_zero]
    exact le_max_left ..
  simp only [Shifted.Panel.amount,Shifted.Panel.mass,Rat.cast_mul,B.angle_span]
  exact mass_bound h k hg hv (fun _ hx => hx.1)
    (fun _ hx => hx.2.trans (quote_le h hg hx.1 r p)) hn (fun _ hx => mark_le h hg hx.1 i)

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
