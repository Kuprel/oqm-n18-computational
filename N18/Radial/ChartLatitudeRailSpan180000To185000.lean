import N18.Radial.ChartLatitudeRail180000To185000C62D64
import N18.Radial.ChartLatitudeRail180000To185000C64D66

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RailSpan180000To185000
open Mesh Tiny.Arch


theorem closed : Secured false (62/1000) (66/1000) 180000 185000 :=
  (Secured.beside (Belt.mistRows_secured Cruise.rail180000To185000C62D64) (Belt.mistRows_secured Cruise.rail180000To185000C64D66))

end Chart.Latitude.RailSpan180000To185000
end
end N18.Interpolation.LabelLaw.Ball
