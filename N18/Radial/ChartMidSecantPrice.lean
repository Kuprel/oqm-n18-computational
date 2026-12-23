import N18.Radial.ChartTinyDeltaCache

namespace N18.Radial.TinyNative.Delta.Quick.Slopes

structure Coefficients where
  a : Int
  b : Int
  c : Int

def coefficients (v : Row Int) : Coefficients :=
  let u := v.get 0
  let d := v.get 1
  ⟨sq*u,radix*(d-u),u+v.get 2-2*d⟩

abbrev Book := Vector Coefficients 22

@[noinline] def book (p : Prices) : Book := Vector.ofFn fun i => coefficients (p.get i)

@[inline] def Coefficients.slope (v : Coefficients) (x : Int) := v.b + x*v.c

/-- For the three prices on consecutive endpoints the incremental slopes are
linear. Their signs, together with the sign of their sum, locate the largest. -/
def Coefficients.best (v : Coefficients) (x y : Int) :=
  let u := v.slope x
  let w := v.slope y
  if 0 ≤ u then
    if 0 ≤ w then v.a+y*(v.b+w)
    else v.a+x*v.b+y*u
  else
    if 0 ≤ u+w then v.a+y*(v.b+w)
    else v.a+x*(v.b+u)

@[inline] def priceAt (x y : Int) (v : Coefficients) :=
  if x ≤ y then v.best x y else v.best y x

def upper (b : Basis) (B : Book) :=
  upDiv (budget (b.caps.map fun k => (k.2,priceAt b.x b.y (B.get k.1)))) cube

def cull (b : Clip) (B : Book) : Option Clip :=
  let f := cutAt b.l b.u b.f (upper b.k B)
  if 0 < f then some {b with f := f} else none

@[noinline] def prune (p : Prices) (bs : List Clip) :=
  let B := book p
  bs.filterMap fun b => cull b B

@[noinline] def runPeel (t : Vec) (U : Cells) : Nat → Values → List Clip → List Clip
  | 0,_,bs => bs
  | n+1,c,bs =>
    let m := fastStock c bs
    let p := ask (cost t U m)
    runPeel t U n m (prune p bs)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Slopes
