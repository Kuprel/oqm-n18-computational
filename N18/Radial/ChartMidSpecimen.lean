import N18.Radial.ChartMidChannels
import N18.Radial.ChartFastBoard

namespace N18.Radial.MidCalc
open N18.Radial.Fast


structure Interval where
  scale : Int
  offset : Int

@[inline] def Interval.fraction (r : Interval) (z : Int) :=
  product r.scale z + r.offset

structure Tones where
  first : Int
  second : Int
  fourth : Int

@[inline] def twice (x : Int) := 2*product x x - unit

@[inline] def tones (x : Int) : Tones :=
  let c := twice x
  ⟨x,c,twice c⟩

@[inline] def Tones.get (t : Tones) (i : Fin 4) : Int :=
  if i.val = 0 then unit else if i.val = 1 then t.first else
    if i.val = 2 then t.second else t.fourth

structure Specimen where
  f : Int
  p : Tones
  demand : Int

@[inline] def Specimen.get (a : Specimen) (i : Fin 9) : Int :=
  Fin.cases (motive:=fun _ => Int) a.demand (fun j =>
    let z := if j.val < 4 then unit-a.f else a.f
    product z (a.p.get ⟨j.val%4,Nat.mod_lt _ (by decide)⟩)) i

@[inline] def Specimen.save (s : Specimen) := cache s.get

end N18.Radial.MidCalc
