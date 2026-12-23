import N18.Radial.ChartTinyDeltaPrism

namespace N18.Radial.TinyNative.Delta

namespace Upfront
open Rank

def early (p v : Values) := create fun i =>
  entry p i + (if i.1.val ≤ 8 then entry v i else 0)

def late (v : Values) := create fun i =>
  if i.1.val ≤ 8 then 0 else entry v i


def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Values) (ss : List Segment) :=
  let y := late (contract U a)
  let ys := bs.map (Reserve.adjust y)
  let w := Reserve.steps U a ys n z
  checkBlocks ys && Midpoint.ready U v a ys w b ss

def fastValid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Values) (ss : List Segment) :=
  let y := late (contract U a)
  let ys := Sail.trim y bs
  let w := Sail.steps U a ys n z
  checkBlocks ys && Midpoint.Fast.ready U v a ys w b ss

end Upfront

def Directed.Pair.funded (p : Directed.Pair) (a : Values) := Directed.Pair.mk
  (Upfront.early p.pos a) (Upfront.early p.neg a)

namespace Upfront
open Quick Directed

def check (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let p := (Glint.prepay x ts).funded (contract d.kernel a)
  let vs := Lumen.stock d p ts
  let y := Upfront.late (contract d.kernel a)
  let ys := Sail.trim y ((Incremental.retainedClips d j vs).map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ entry a i)) &&
    p.check && vs.all Quick.Clip.ok && checkBlocks ys &&
    qs.any (Prism.test d.kernel d.t a ys n)

end Upfront
end N18.Radial.TinyNative.Delta
