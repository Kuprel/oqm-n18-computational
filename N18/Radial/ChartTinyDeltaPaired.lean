import N18.Radial.ChartTinyDeltaSplit

namespace N18.Radial.TinyNative.Delta

namespace Paired

structure Bounds where
  full : Index (Index Rat)
  low : Index (Index Rat)
  high : Index (Index Rat)

@[noinline] def trio (D : Key → Node) (base top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := matrixCache (base.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  Bounds.mk (Cap.clip m.read n.read l u) (Cap.clip m.read n.read l l)
    (Cap.clip m.read n.read u u)

def pin (D : Key → Node) (U : Cells) (w r : Values) :=
  Cap.allowed D U && schurTest U w (perron U w r) r

def both (D : Key → Node) (L R : Cells) (a w : Values) (ys : List Block) :=
  let r := Reserve.charges a ys w
  pin D L w r && pin D R w r

def valid (D : Key → Node) (U L R : Cells) (a : Values) (bs : List Block)
    (n : Nat) (z : Values) :=
  let v := Split.late (contract U a)
  let ys := bs.map (Reserve.adjust v)
  let w := Reserve.steps U a ys n z
  checkBlocks ys && both D L R a w ys

def check (x : Desk) (L R : Cells) (a : Values) (j n : Nat) (z : Values) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.nodes x.kernel L R a ((Quick.retainedClips x j bs).map Quick.Clip.decode) n z

end Paired

end N18.Radial.TinyNative.Delta
