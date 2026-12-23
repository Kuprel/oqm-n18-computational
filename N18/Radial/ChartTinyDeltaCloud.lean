import N18.Radial.ChartTinyDeltaFoam
import N18.Radial.ChartMidSky

namespace N18.Radial.TinyNative.Delta


namespace Cloud
open Directed Quick

structure Cache where
  easy : Bool
  blocks : List Block

def fixed (s : Rat) (t : Sky.Tile) :=
  let b := t.y.b
  (!b.k.straight) || decide (rat t.P.z.b < Foam.cut b.b) ||
    decide (rat (Vane.longitude t.P).b ≤ -Foam.amount s (rat t.P.z.b))

@[noinline] def rows (s : Rat) (d : Desk) (p : Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  ts.map fun t => Cache.mk (fixed s t) (Sky.retain d.nodes d.rates d.frame p b F t)

@[noinline] def stock (rs : List Cache) := (rs.flatMap Cache.blocks).map Outline.pack

@[noinline] def tested (d : Desk) (rs : List Cache) (zs : List Clip) :=
  let v := Lee.cap d zs
  rs.all (fun r => r.easy || (sift r.blocks v).isEmpty)

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Sky.board d.frame ts
  let U := (Foam.board s d.nodes x.raw d.kernel).read
  let p := (Sky.prepare x bs).funded (contract U a)
  let rs := rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Incremental.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Cloud
end N18.Radial.TinyNative.Delta
