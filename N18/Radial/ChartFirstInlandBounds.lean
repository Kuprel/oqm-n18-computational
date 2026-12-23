import N18.Radial.ChartMidShortCost

namespace N18.Radial.TinyNative.Delta.Quick.Bounds

structure Edge where
  lo : Int
  hi : Int

def limits (v : Row Int) : Edge :=
  let a := v.get 0
  let b := v.get 1
  let c := v.get 2
  ⟨min (100*radix) (min a (min b c)),max 0 (max a (max b c))⟩

abbrev Table := Vector Edge 22

@[noinline] def table (p : Prices) : Table := Vector.ofFn fun i => limits (p.get i)

@[inline] def ordinary (B : Slopes.Book) (b : Clip) :=
  cutAt b.l b.u b.f (Rolling.upper b.k B)

/-- Prices inside a cell are convex combinations of three coefficients.
Avoid the full price arithmetic when the possible range is decisive. -/
def fraction (B : Slopes.Book) (t : Table) (b : Clip) :=
  match b.k.caps with
  | [i,j] =>
    let I := t.get i.1
    let J := t.get j.1
    if 0 ≤ b.k.x ∧ b.k.x ≤ radix ∧ 0 ≤ b.k.y ∧ b.k.y ≤ radix then
      if I.hi < b.l ∧ J.hi < b.l then 0
      else if b.u ≤ I.lo ∧ b.u ≤ J.lo ∧ b.l ≤ b.u ∧ 0 ≤ i.2 ∧ 0 ≤ j.2 then b.f
      else ordinary B b
    else ordinary B b
  | _ => ordinary B b

def update (B : Slopes.Book) (t : Table) (d : Rolling.Stage) (b : Clip) : Rolling.Stage :=
  let f := fraction B t b
  if 0 < f then
    if b.f = f then ⟨d.total,b::d.out⟩
    else ⟨accumulate d.total {b with f := f-b.f},{b with f := f}::d.out⟩
  else ⟨accumulate d.total {b with f := -b.f},d.out⟩

@[noinline] def advance (m : Prices) (p : Prices) (bs : List Clip) :=
  bs.foldl (update (Slopes.book p) (table p)) ⟨m,[]⟩

open Incremental

@[noinline] def loop (t : Vec) (U : Cells) :
    Nat → Values → List Clip → Prices → (Values → Journal) → List Clip
  | 0,_,bs,_,_ => bs
  | n+1,c,bs,y,next =>
    let m := Rolling.stock c y
    let q := next m
    let p := ask (Incremental.pay q)
    let d := advance y p bs
    loop t U n m d.out.reverse d.total (refresh t U m q)

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  loop t U n c bs (sumMass bs) (fresh t U)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Bounds
