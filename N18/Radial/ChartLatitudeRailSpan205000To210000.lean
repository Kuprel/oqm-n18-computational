import N18.Radial.ChartLatitudeRail205000To210000C60D62
import N18.Radial.ChartLatitudeRail205000To210000C62D64
import N18.Radial.ChartLatitudeRail205000To210000C64D66
import N18.Radial.ChartLatitudeRail205000To210000C66D67
import N18.Radial.ChartLatitudeRail205000To210000C67D68
import N18.Radial.ChartTinyArchLevel210000C68

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RailSpan205000To210000
open Mesh Tiny.Arch


theorem closed : Secured false (60/1000) (70/1000) 205000 210000 :=
  (Secured.beside (Secured.beside (Secured.beside (Secured.beside (Secured.beside (Belt.saltRows_secured Cruise.rail205000To210000C60D62) (Belt.saltRows_secured Cruise.rail205000To210000C62D64)) (Belt.saltRows_secured Cruise.rail205000To210000C64D66)) (Belt.saltRows_secured Cruise.rail205000To210000C66D67)) (Belt.saltRows_secured Cruise.rail205000To210000C67D68)) Cruise.level210000C68Secured)

end Chart.Latitude.RailSpan205000To210000
end
end N18.Interpolation.LabelLaw.Ball
