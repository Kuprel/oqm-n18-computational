import N18.Radial.ChartTinyDeltaTide

namespace N18.Radial.TinyNative.Delta

namespace Offset
open Rank

/-- A heterogeneous diagonal allowance. The auxiliary matrix receives
one diagonal correction per northern axis before the power iteration. -/
def candidate (U : Cells) (w r b : Values) : Model :=
  let a := Condensed.reduced U w r
  let t := create fun i => (1-entry b i) * entry w i / (2*entry r i)
  let V := fun i j => entry (entry a i) j +
    (if i.1.val < 9 ∧ i.1 = j.1 ∧ i.2.2 = j.2.2 then entry t i else 0)
  let q := Rank.model V w r 1
  let D := create fun i =>
    (if i.1.val < 9 then entry b i else Condensed.fraction) * entry w i / entry r i
  let u := create fun i => if i.1.val < 9 then entry q.u i else 0
  ⟨D,u⟩

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Values) (ss : List Segment) :=
  let r := Reserve.charges a ys w
  let M := candidate U w r b
  let es := Curve.tables ys w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Bound.certify U v M w r es ss

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Values) (ss : List Segment) :=
  let y := Split.late (contract U a)
  let ys := bs.map (Reserve.adjust y)
  let w := Reserve.steps U a ys n z
  checkBlocks ys && ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Values) (ss : List Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.retainedClips x j bs).map Quick.Clip.decode) n z b ss

namespace Fast

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Values) (ss : List Segment) :=
  let js := Quick.Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  let M := Offset.candidate U w r b
  let es := Reuse.tables js f w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Tide.certify U v M w r es ss

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Values) (ss : List Rank.Segment) :=
  let y := Split.late (contract U a)
  let ys := Sail.trim y bs
  let w := Sail.steps U a ys n z
  checkBlocks ys && ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Values) (ss : List Rank.Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.Fees.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.Outline.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.Incremental.retainedClips x j bs).map Quick.Clip.decode) n z b ss


end Fast

end Offset
end N18.Radial.TinyNative.Delta
