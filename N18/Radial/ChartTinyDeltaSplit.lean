import N18.Radial.ChartTinyDeltaReserve

namespace N18.Radial.TinyNative.Delta

namespace Split

def early (p v : Values) := create fun i =>
  entry p i + (if i.1.val ≤ 1 then entry v i else 0)

def late (v : Values) := create fun i =>
  if i.1.val ≤ 1 then 0 else entry v i

def valid (U : Cells) (a : Values) (bs : List Block) (n : Nat) (z : Values) :=
  let v := late (contract U a)
  let ys := bs.map (Reserve.adjust v)
  let w := Reserve.steps U a ys n z
  let r := Reserve.charges a ys w
  checkBlocks ys && schurTest U w (perron U w r) r

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) :=
  let ts := Quick.precompute x
  let p := early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel a ((Quick.retainedClips x j bs).map Quick.Clip.decode) n z

end Split

end N18.Radial.TinyNative.Delta
