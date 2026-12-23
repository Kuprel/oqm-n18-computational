import N18.Radial.ChartTinyDeltaLimit

namespace N18.Radial.TinyNative.Delta

namespace Condensed

open Rank

def fraction : Rat := 999/1000

/-- In the compressed matrix, a southern coefficient is first
charged at a fixed fraction of its individual ledger allowance.
The subsequent integer Gram check uses the original matrix. -/
@[noinline] def reduced (U : Cells) (w r : Values) :=
  let ys := create fun i => if i.1.val < 9 then 0
    else entry r i / (fraction * entry w i)
  create fun i => create fun j =>
    if i.1.val < 9 ∧ j.1.val < 9 then
      let v := U i j + sum fun k =>
        if k.1.val < 9 then 0 else U i k * entry ys k * U k j
      toQ (v * scale).floor
    else 0

def candidate (U : Cells) (w r : Values) (b : Rat) : Model :=
  let a := reduced U w r
  let V := fun i j => entry (entry a i) j
  let q := Rank.model V w r b
  let D := create fun i =>
    if i.1.val < 9 then entry q.D i else fraction * entry w i / entry r i
  let u := create fun i => if i.1.val < 9 then entry q.u i else 0
  ⟨D,u⟩

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Rat) (ss : List Segment) :=
  let r := Reserve.charges a ys w
  let M := candidate U w r b
  let es := Curve.tables ys w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Bound.certify U v M w r es ss

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Rat) (ss : List Segment) :=
  let y := Split.late (contract U a)
  let ys := bs.map (Reserve.adjust y)
  let w := Reserve.steps U a ys n z
  checkBlocks ys && ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Rat) (ss : List Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Condensed

end N18.Radial.TinyNative.Delta
