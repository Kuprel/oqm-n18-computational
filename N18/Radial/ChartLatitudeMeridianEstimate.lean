import N18.Radial.ChartLatitudeMeridianAmount
import N18.Radial.ChartTinyBarrier

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

namespace LatitudeBand
open Arch

def estimate (g : Base) (r : TinyNative.Delta.Rates) (B : Panel) (l u : ℚ)
    (p w : Axis → ℚ) (s : ℚ) :=
  amount g B l u ((prepare g r B l u).limit Pole.Native.table p w s)

def active (Q : Scenario) (p w : Axis → ℚ) (D : Set Table) :=
  sublevel D (Q.residual (fun i => (w i:ℝ))) (fun i => (p i:ℝ))

theorem charges {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {B : Panel} {l u : ℚ} (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hl : 0 ≤ l)
    (p w : Axis → ℚ) (s : ℚ) :
    Charges (active Q p w ((panel Q.T B l u).cut 1))
      (fun i => (estimate g r B l u p w s i:ℝ)) :=
  fun i => fixed_mean h hb hn _ (fun _ hx =>
    ⟨hx.1,thin h k hb hn hl hx.1 hx.2 s⟩) i

end LatitudeBand


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
