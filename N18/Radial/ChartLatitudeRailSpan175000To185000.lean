import N18.Radial.ChartLatitudeRail175000To180000C66D68
import N18.Radial.ChartLatitudeRail180000To185000C66D68
import N18.Radial.ChartLatitudeRail175000To180000C68D69
import N18.Radial.ChartLatitudeRail175000To180000C69D70
import N18.Radial.ChartLatitudeRail180000To185000C68D69
import N18.Radial.ChartLatitudeRail180000To185000C69D70

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RailSpan175000To185000
open Mesh Tiny.Arch


theorem closed : Secured false (66/1000) (70/1000) 175000 185000 :=
  (Secured.beside (Secured.next (Belt.mistRows_secured Cruise.rail175000To180000C66D68) (Belt.mistRows_secured Cruise.rail180000To185000C66D68)) (Secured.next (Secured.beside (Belt.mistRows_secured Cruise.rail175000To180000C68D69) (Belt.mistRows_secured Cruise.rail175000To180000C69D70)) (Secured.beside (Belt.mistRows_secured Cruise.rail180000To185000C68D69) (Belt.mistRows_secured Cruise.rail180000To185000C69D70))))

end Chart.Latitude.RailSpan175000To185000
end
end N18.Interpolation.LabelLaw.Ball
