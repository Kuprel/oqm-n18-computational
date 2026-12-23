import N18.Radial.ChartFirstInlandBounds

namespace N18.Radial.TinyNative.Delta.Quick.Mark

/-- A lower witness takes both Bernstein factors and one cap weight on
a dyadic grid.  The remaining weight is charged at the smaller price. -/
def width : Nat := 4096
def step : Nat := 536870912

def dot (x y : Nat) (v : Row Int) : Nat :=
  let z := x*y
  min (100 * 2199023255552)
    ((x*x*(v.get 0).toNat + (z+z)*(v.get 1).toNat + y*y*(v.get 2).toNat)/(width*width))

def part (u v : Nat) (m : Int) :=
  let d := min width (m.toNat / step)
  (width-d)*v+d*u

def blend (u v : Nat) (m n : Int) :=
  if v ≤ u then part u v m else part v u n

def paid (p : Prices) (b : Clip) (i j : Key × Int) : Bool :=
  let y := b.k.x.toNat
  let x := (2199023255552-y)/step
  let y := y/step
  decide (width*b.u.toNat ≤ blend (dot x y (p.get i.1)) (dot x y (p.get j.1)) i.2 j.2)

def fraction (p : Prices) (B : Slopes.Book) (t : Bounds.Table) (b : Clip) :=
  match b.k.caps with
  | [i,j] =>
    let I := t.get i.1
    let J := t.get j.1
    if 0 ≤ b.k.x ∧ b.k.x ≤ radix ∧ b.l ≤ b.u ∧ 0 ≤ i.2 ∧ 0 ≤ j.2 ∧
        0 ≤ I.lo ∧ 0 ≤ J.lo then
      if b.u ≤ I.lo ∧ b.u ≤ J.lo then b.f
      else if I.hi < b.l ∧ J.hi < b.l ∧ 0 ≤ b.k.y ∧ b.k.y ≤ radix then 0
      else if paid p b i j then b.f else Bounds.ordinary B b
    else Bounds.ordinary B b
  | _ => Bounds.ordinary B b

def update (p : Prices) (B : Slopes.Book) (t : Bounds.Table) (d : Rolling.Stage) (b : Clip) : Rolling.Stage :=
  let f := fraction p B t b
  if 0 < f then
    if b.f = f then ⟨d.total,b::d.out⟩
    else ⟨accumulate d.total {b with f := f-b.f},{b with f := f}::d.out⟩
  else ⟨accumulate d.total {b with f := -b.f},d.out⟩

@[noinline] def advance (m : Prices) (p : Prices) (bs : List Clip) :=
  bs.foldl (update p (Slopes.book p) (Bounds.table p)) ⟨m,[]⟩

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

end N18.Radial.TinyNative.Delta.Quick.Mark
