import N18.Radial.ChartFirstInlandRun7705
import N18.Radial.ChartFirstInlandSweep6
import N18.Radial.ChartFirstInlandSweep7
import N18.Radial.ChartFirstInlandSweep8
import N18.Radial.ChartFirstInlandSweep9

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem chain {l m u : ℕ} (a : Covers l m) (b : Covers m u) : Covers l u := by
  intro w hw k hk hc hd
  rcases lt_or_ge (w.start+k) m with he|he
  · exact a w hw k hk hc he
  · exact b w hw k hk he hd

theorem east : Done 999815 1000000 54000 60000 :=
  above outer
    (above (across Sweep7.done Sweep4.done)
      (across Sweep9.done (across Sweep8.done (across Sweep6.done polar))))

theorem run7408 : Covers 7408 7804 := row east (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
