import N18.Radial.ChartTinyDeltaFjord
import N18.Radial.ChartFirstInlandMark

namespace N18.Radial.TinyNative.Delta

namespace Surf
open Quick Directed Cloud Fjord

@[noinline] def ten := arcRow 10
@[noinline] def eleven := arcRow 11

def ring (n : Nat) :=
  if n = 10 then ten else if n = 11 then eleven else arcs n

def strip (l : Corridor) : List Parcel :=
  l.spans.flatMap fun s =>
    (ring s.n).map fun y => Parcel.mk ⟨l.k,l.b,l.pos,y⟩ s.l s.u

@[noinline] def precompute (x : Desk) := x.lanes.flatMap strip

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Fjord.board d.frame ts
  let U := (Shore.board s d.nodes x.raw d.kernel).read
  let p := (Fjord.front x bs).funded (contract U a)
  let rs := Fjord.rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Mark.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  decide (0 < basic d.frame) && Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Surf
end N18.Radial.TinyNative.Delta
