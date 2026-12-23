import N18.Radial.ChartLatitudeMeridianGrid
import N18.Radial.ChartTinyDeltaDual
import N18.Radial.ChartTinyDeltaWind

namespace N18.Radial.TinyNative.Delta.Meridian
open Shifted

namespace Journal

structure Book where
  main : List Sector
  aside : List Meter.Bucket

def field (D : Key → Node) (g : Base) (r : Rates) (l u : Rat) (a : Arc) : Sector :=
  let b := BandData.mk .axis true true a
  let P := sweepAt g b l u
  ⟨⟨Vane.sheet D g b l u,l,u,lead r g b l u,follow r g b l u,rat g.c.a,rat g.c.b⟩,P,a,g.ik⟩

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence)
    (ts : List Track) : Book :=
  let main := ss.flatMap fun s => (Quick.arcRow s.n).map (field D g r s.l s.u)
  ⟨main,Meter.arrange (Shifted.book D g r ts)⟩

def offered (t : Vec) (b : Bool) (m a : Axis → Rat) (v : Rat) :=
  let x := max 0 v
  x * quota b + TinyNative.sum fun j =>
    max 0 (a j - x * Delta.tariff t b j.1) * m j

def best (t : Vec) (b : Bool) (m a : Axis → Rat) :=
  let qs := Current.axes.filterMap fun i =>
    let z := Delta.tariff t b i.1
    if z = 0 ∨ m i = 0 then none else some (a i / z,z*m i)
  probePrice (qs.mergeSort fun x y => x.1 ≥ y.1) (quota b)

@[noinline] def quotes (t : Vec) (U : Cells) (m : Axis → Rat) :=
  (tabulate fun i =>
    min (offered t false m (U i) (best t false m (U i)))
        (offered t true m (U i) (best t true m (U i)))).get

def select (m n : Axis → Rat) (i : Axis) := if 9 ≤ i.1.val then n i else m i

def round (x : Rat) : Rat := ((-(-x * 1000000000000000).floor : Int):Rat)/1000000000000000

@[noinline] def settle (D : Key → Node) (t : Vec) (U : Cells) (b : Book)
    (w m : Axis → Rat) :=
  let p := quotes t U m
  let a := (Meter.tally b.aside (Meter.series p)).get
  let u := (tabulate (select m (fun i => min (m i) (a i)))).get
  let z := (sumGrid D (quotes t U u) w b.main).get
  tabulate (select (fun i => min (m i) (z i)) u)

def initial (c : Vec) :=
  let v := seed c
  tabulate fun i => 2 * entry v i

def loop (D : Key → Node) (t c : Vec) (U : Cells) (b : Book)
    (w : Axis → Rat) : Nat → Index Rat
  | 0 => initial c
  | n+1 =>
    let m := loop D t c U b w n
    let next := settle D t U b w m.get
    tabulate fun i => round (next.get i)

@[noinline] def finalPrices (U : Cells) (m : Axis → Rat) :=
  let v := (tabulate fun i => TinyNative.sum fun j => U i j * m j).get
  fun i => if decide (0 < i.1.val ∧ i.1.val < 9) then v i else 0

@[noinline] def accept (D : Key → Node) (t c : Vec) (U : Cells) (b : Book)
    (w : Axis → Rat) (n : Nat) :=
  let m := loop D t c U b w n
  Meridian.clear D (finalPrices U m.get) w b.main

end Journal
end N18.Radial.TinyNative.Delta.Meridian
