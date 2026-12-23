import N18.Radial.ChartMidTrack
import N18.Radial.ChartMidCircular

namespace N18.Radial.MidCalc
open N18.Radial.Fast


structure Axis where
  axial : Int
  side : Int
  data : List Track

@[inline] def Axis.project (a : Axis) (z h : Int) :=
  clamp (product a.axial z + product a.side h)

@[inline] def Track.atHeight (q : Track) (s : Bool) (z : Int) :=
  q.get s false + product z (q.get s true)

structure Channels where
  straight : Int
  round : Int

@[inline] def Axis.atPoint (a : Axis) (z h : Int) : Channels :=
  let t := sample a.data (a.project z h)
  ⟨t.atHeight true z,t.atHeight false z⟩

@[inline] def Channels.get (r : Channels) (s : Bool) :=
  if s then r.straight else r.round

@[inline] def take (v : Int) (select positive : Bool) :=
  if select then (if positive then v else -v) else 0

@[inline] def combineBoth (s b j k : Bool) (A B : Channels) :=
  take (A.get s) j b + take (B.get s) k b

end N18.Radial.MidCalc
