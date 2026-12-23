import N18.Radial.ChartLatitudeMeridianRoute
import N18.Radial.ChartMidMeridianSpan

namespace N18.Radial.TinyNative.Delta.Meridian.Sky
open Shifted Quick

def field (F : Outline.Family) (g : Base) (r : Rates) (u : Forge.Settings × Forge.Settings)
    (s : Fence) (a : Arc) : Sector :=
  let b := BandData.mk .axis true true a
  let x := b.shift s.l s.u
  let P := project g a.lon x
  let A := Vane.Pane.mk (Outline.mask F g b s.l s.u P) (Vane.longitude P)
  let w := Forge.toll r g u b x P
  ⟨⟨A,s.l,s.u,w b.flag,w (!b.flag),rat g.c.a,rat g.c.b⟩,P,a,g.ik⟩

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence)
    (ts : List Track) : Journal.Book :=
  let make := field (Outline.family D) g r (Forge.sheets r g)
  let main := ss.flatMap fun s => (Quick.arcRow s.n).map (make s)
  ⟨main,Span.book D g r ts⟩

end N18.Radial.TinyNative.Delta.Meridian.Sky
