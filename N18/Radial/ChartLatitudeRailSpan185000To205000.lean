import N18.Radial.ChartLatitudeRail185000To195000C60D62
import N18.Radial.ChartLatitudeRail195000To205000C60D62
import N18.Radial.ChartLatitudeRail185000To205000C62D64
import N18.Radial.ChartLatitudeRail185000To195000C64D66
import N18.Radial.ChartLatitudeRail195000To205000C64D66
import N18.Radial.ChartLatitudeRail185000To195000C66D68
import N18.Radial.ChartLatitudeRail195000To205000C66D68
import N18.Radial.ChartLatitudeRail185000To195000C68D70
import N18.Radial.ChartLatitudeRail195000To205000C68D70

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RailSpan185000To205000
open Mesh Tiny.Arch


theorem closed : Secured false (60/1000) (70/1000) 185000 205000 :=
  (Secured.beside (Secured.beside (Secured.beside (Secured.beside (Secured.next (Belt.saltRows_secured Cruise.rail185000To195000C60D62) (Belt.saltRows_secured Cruise.rail195000To205000C60D62)) (Belt.saltRows_secured Cruise.rail185000To205000C62D64)) (Secured.next (Belt.saltRows_secured Cruise.rail185000To195000C64D66) (Belt.saltRows_secured Cruise.rail195000To205000C64D66))) (Secured.next (Belt.saltRows_secured Cruise.rail185000To195000C66D68) (Belt.saltRows_secured Cruise.rail195000To205000C66D68))) (Secured.next (Belt.saltRows_secured Cruise.rail185000To195000C68D70) (Belt.saltRows_secured Cruise.rail195000To205000C68D70)))

end Chart.Latitude.RailSpan185000To205000
end
end N18.Interpolation.LabelLaw.Ball
