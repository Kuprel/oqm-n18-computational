import N18.Radial.ChartTinyArchPierDue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Berth

def evaluate (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : Block :=
  let P := sweepAt g b l u
  let z := rat P.z.a
  let e := P.mask D g b l u
  let v := settle D e p z
  let L := Beam.north l u z (rat P.z.b) (basic g) (lead r g b l u) (follow r g b l u) v
  L.block e l u

def segmentAt (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : List Block :=
  if b.north then [evaluate D r g p b l u]
  else
    let L := ridge g b l u
    let f := L.breakpoint l u
    if f < u then
      let e := exposure D g b f u
      [(L.times (lead r g b l u)).block e f u]
    else []

def chartAt (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair)
    (b : BandData) (l u : ℚ) :=
  segmentAt D r g (p.rate (Vane.longitude (sweepAt g b l u))) b l u

def retainAt (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair)
    (b : BandData) (l u : ℚ) :=
  Lumen.slim g b l u (chartAt D r g p b l u)

def retained (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair)
    (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap fun y => retainAt D r g p y.b y.l y.u

def guard (s : ℚ) (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (v : Values) (y : Parcel) :=
  Foam.fixed s g y.b y.l y.u ||
    (sift (retainAt D r g p y.b y.l y.u) v).isEmpty

end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
