import N18.Radial.ChartTinyFocusBuckets

namespace N18.Radial.TinyNative.Delta.Meridian.Aside

open Shifted

structure Pending where
  sum : Meter.Grid
  kept : List Meter.Bucket

def add (p : Meter.Grid) (v : Pending) (b : Meter.Bucket) :=
  let w := Meter.bucketWidth p b
  if w = 0 then v else
    Pending.mk (b.entries.foldl (Meter.add w) v.sum) (b :: v.kept)

def empty : Pending := ⟨⟨Quick.empty,Quick.empty⟩,[]⟩

@[noinline] def assess (bs : List Meter.Bucket) (p : Meter.Grid) :=
  bs.foldl (add p) empty

@[noinline] def step (bs : List Meter.Bucket) (p : Axis → Rat) :=
  let v := assess bs (Meter.series p)
  (tabulate fun i => Meter.decode (v.sum.get i),v.kept.reverse)

end N18.Radial.TinyNative.Delta.Meridian.Aside
