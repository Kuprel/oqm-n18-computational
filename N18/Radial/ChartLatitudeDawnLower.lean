import N18.Radial.ChartFirstInlandTerminal
import N18.Radial.ChartLatitudeRise1173
import N18.Radial.ChartLatitudeRise1175
import N18.Radial.ChartLatitudeRise1181
import N18.Radial.ChartLatitudeRise1182
import N18.Radial.ChartLatitudeRise1176
import N18.Radial.ChartLatitudeRise1172
import N18.Radial.ChartLatitudeRise1179
import N18.Radial.ChartLatitudeRise1184
import N18.Radial.ChartLatitudeRise1185
import N18.Radial.ChartLatitudeRise1190
import N18.Radial.ChartLatitudeRise1191
import N18.Radial.ChartLatitudeRise1194
import N18.Radial.ChartLatitudeRise1195
import N18.Radial.ChartLatitudeRise1198

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn
open Chart.First.Inland.Terminal


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem rest : Done 999815 999850 1000 5000 :=
  (across (across (across (across (across Rise1173.done Rise1175.done) Rise1181.done) Rise1182.done) Rise1176.done) Rise1172.done)

theorem tip : Done 999850 1000000 1300 5000 :=
  (across (across (across (across (across Rise1184.done Rise1185.done) Rise1190.done) Rise1191.done) Rise1194.done) Rise1195.done)

theorem lower : Done 999815 1000000 1000 5300 :=
  across (above rest (across (show Done 999850 1000000 1000 1300 from by
    intro p t E hp hq ht hi hc he
    exact Rise1179.done hp hq ht ⟨⟨(by norm_num [Mesh.rad] : Mesh.rad 999815 ≤ Mesh.rad 999850).trans hi.1.1,hi.1.2⟩,hi.2⟩ hc he) tip)) Rise1198.done

theorem lowerRuns : Covers 0 1521 := row lower (by decide +kernel)

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball
