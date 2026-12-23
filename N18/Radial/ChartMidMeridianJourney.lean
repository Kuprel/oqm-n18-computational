import N18.Radial.ChartLatitudeMeridianSky
import N18.Radial.ChartMidMeridianTravel

namespace N18.Radial.TinyNative.Delta.Meridian.Travel
open Shifted Quick

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence)
    (ts : List Track) : Journal.Book :=
  let make := Sky.field (Outline.family D) g r (Forge.sheets r g)
  let main := ss.flatMap fun s => (Quick.arcRow s.n).map (make s)
  ⟨main,Travel.book D g r ts⟩

end N18.Radial.TinyNative.Delta.Meridian.Travel
