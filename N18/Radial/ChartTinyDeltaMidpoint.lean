import N18.Radial.ChartTinyDeltaOffset

namespace N18.Radial.TinyNative.Delta

namespace Midpoint
open Rank

def center (l h : Int) := (l+h)/2

def sample (l : Int) (s : Segment) : Segment := ⟨center l s.high,s.eta⟩

def safe (l h k : Int) (e z : Rat) :=
  let d := max (toQ k-toQ l) (toQ h-toQ k)
  decide (0 < k ∧
    z*(toQ k)^2+2*toQ k*e*(27/2000)+d^2 ≤ (toQ k)^2)

def passed (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (l : Int) (s : Segment) :=
  if 0 < l ∧ 0 < s.high then
    let c := sample l s
    Bound.passed v M w a es c.high c &&
      safe l s.high c.high c.eta (spends (Bound.marks v M w a es c.high c))
  else Bound.passed v M w a es l s

def covers (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v M w a es l s && (decide (s.high ≤ 0) || covers v M w a es s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M w a es 0 ss

namespace Fast

def passed (v : Vec) (M : Model) (w a : Values) (gs : Shelf Tide.Table) (l : Int) (s : Segment) :=
  let picked := decide (0 < l ∧ 0 < s.high)
  let c := if picked then sample l s else s
  let k := if picked then c.high else l
  let r := Tide.marks v M w a gs k c
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ c.eta ∧ z ≤ 1 ∧ 2*c.eta*(27/2000) ≤ (1-z)*toQ k) &&
    (!picked || safe l s.high k c.eta z)

def covers (v : Vec) (M : Model) (w a : Values) (gs : Shelf Tide.Table) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v M w a gs l s && (decide (s.high ≤ 0) || covers v M w a gs s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M w a (Tide.guides es) 0 ss

end Fast

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Values) (ss : List Segment) :=
  let r := Reserve.charges a ys w
  let M := Offset.candidate U w r b
  let es := Curve.tables ys w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Midpoint.certify U v M w r es ss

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
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Midpoint.Fast.certify U v M w r es ss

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

end Midpoint
end N18.Radial.TinyNative.Delta
