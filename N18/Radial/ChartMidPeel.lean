import N18.Radial.ChartTinyDeltaCache

namespace N18.Radial.TinyNative.Delta.Quick.Shared

structure Terms where
  a : Int
  b : Int
  c : Int

def terms (x y : Int) : Terms :=
  let z := x * y
  ⟨(radix-x)*(radix-y),radix*(x+y)-2*z,z⟩

@[inline] def Terms.dot (a : Terms) (v : Row Int) :=
  a.a * v.get 0 + a.b * v.get 1 + a.c * v.get 2

structure Quotes where
  low : Terms
  cross : Terms
  high : Terms

def quotes (x y : Int) : Quotes := ⟨terms x x,terms x y,terms y y⟩

@[inline] def Quotes.price (q : Quotes) (v : Row Int) : Int :=
  max (q.low.dot v) (max (q.cross.dot v) (q.high.dot v))

structure Rule where
  clip : Clip
  q : Quotes

def rule (b : Clip) : Rule := ⟨b,quotes b.k.x b.k.y⟩

def Rule.upper (r : Rule) (p : Prices) :=
  upDiv (budget (r.clip.k.caps.map fun k => (k.2,r.q.price (p.get k.1)))) cube

def Rule.cull (r : Rule) (p : Prices) : Option Rule :=
  let b := r.clip
  let f := cutAt b.l b.u b.f (r.upper p)
  if 0 < f then some ⟨{b with f := f},r.q⟩ else none

@[noinline] def cullAll (p : Prices) (rs : List Rule) :=
  rs.filterMap fun r => r.cull p

@[noinline] def total (rs : List Rule) : Prices :=
  rs.foldl (fun a r => accumulate a r.clip) empty

def stock (c : Values) (rs : List Rule) :=
  let y := total rs
  create fun i => min (entry c i) (((entry y i : Int):Rat)/cube)

@[noinline] def step (t : Vec) (U : Cells) : Nat → Values → List Rule → List Rule
  | 0,_,rs => rs
  | n+1,c,rs =>
    let m := stock c rs
    let p := ask (cost t U m)
    step t U n m (cullAll p rs)

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  (step t U n c (bs.map rule)).map Rule.clip

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Shared
