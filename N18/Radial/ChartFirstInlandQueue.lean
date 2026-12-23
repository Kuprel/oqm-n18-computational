import N18.Radial.ChartFirstInlandMark

namespace N18.Radial.TinyNative.Delta.Quick.Queue

abbrev Quote := Rat × Axis
abbrev Order := List Quote
abbrev Lists := Shelf (Order × Order)

def prices (t : Vec) (b : Bool) (a : Axis → Rat) : Order :=
  (List.finRange 9).flatMap fun i =>
    let k : Key := ⟨i.val, by omega⟩
    let z := tariff t b k
    if z = 0 then []
    else (List.finRange 3).map fun j => (a (k,true,j) / z,(k,true,j))

def prior (x y : Quote) := decide (x.1 ≥ y.1)

@[noinline] def lists (t : Vec) (U : Cells) : Lists :=
  create fun i => ((prices t true (U i)).mergeSort prior,(prices t false (U i)).mergeSort prior)

@[noinline] def weights (t : Vec) (b : Bool) (v : Values) :=
  create fun i => 2*tariff t b i.1*entry v i

/-- The rates, and therefore the order of a greedy proposal, depend only on
the kernel. Each round updates just the offered masses. -/
def seek (v w : Values) : Order → Rat → Rat
  | [],_ => 0
  | q::qs,x =>
    if entry v q.2 = 0 then seek v w qs x
    else
      let m := entry w q.2
      if x ≤ m then q.1 else seek v w qs (x-m)

def alter (t : Vec) (b : Bool) (v : Values) (a : Axis → Rat)
    (prev : Incremental.Quote) (ds : List Incremental.Change) (lam : Rat) : Incremental.Quote :=
  if lam = prev.lambda then
    let f := if lam = 0 then fun j => max 0 (a j) else Incremental.coefficient t b a (max 0 lam)
    ⟨lam,prev.price + Incremental.adjust ds f⟩
  else ⟨lam,dual t b v a lam⟩

def row (t : Vec) (v : Values) (a : Axis → Rat)
    (prev : Incremental.Quote × Incremental.Quote) (ds : List Incremental.Change)
    (w z : Values) (p : Order × Order) :=
  let l := seek v w p.1 (quota true)
  let r := seek v z p.2 (quota false)
  let x := alter t true v a prev.1 ds l
  if l = 0 ∧ r = 0 then (x,x) else (x,alter t false v a prev.2 ds r)

@[noinline] def refresh (t : Vec) (U : Cells) (L : Lists) (u : Values)
    (q : Incremental.Journal) (v : Values) : Incremental.Journal :=
  let ds := Incremental.changes u v
  let w := weights t true v
  let z := weights t false v
  create fun i => row t v (U i) (entry q i) ds w z (entry L i)

@[noinline] def loop (t : Vec) (U : Cells) (L : Lists) :
    Nat → Values → List Clip → Prices → (Values → Incremental.Journal) → List Clip
  | 0,_,bs,_,_ => bs
  | n+1,c,bs,y,next =>
    let m := Rolling.stock c y
    let q := next m
    let p := ask (Incremental.pay q)
    let d := Mark.advance y p bs
    loop t U L n m d.out.reverse d.total (refresh t U L m q)

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  loop t U (lists t U) n c bs (sumMass bs) (Incremental.fresh t U)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Queue
