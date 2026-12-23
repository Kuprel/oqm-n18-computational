import N18.Radial.ChartFirstInlandQueue

namespace N18.Radial.TinyNative.Delta.Quick.Hull

def axesOf (k : Key) : List Axis :=
  [(k,true,0),(k,true,1),(k,true,2),(k,false,0),(k,false,1),(k,false,2)]

def axes := (List.finRange 22).flatMap axesOf

def common (f : Axis → Rat) (xs : List Axis) :=
  xs.foldr (fun i d => Nat.lcm (f i).den d) 1

def scaled (d : Nat) (x : Rat) : Int := x.num * (d/x.den : Nat)

structure Term where
  i : Axis
  r : Int
  t : Int

structure Sheet where
  d : Nat
  ts : List Term

structure Fund where
  d : Nat
  w : Shelf Int

def token (d : Nat) (a z : Axis → Rat) (i : Axis) : Option Term :=
  let x := a i
  let y := z i
  if x ≤ 0 ∧ 0 ≤ y then none
  else some ⟨i,scaled d x,scaled d y⟩

def sheet (t : Vec) (b : Bool) (a : Axis → Rat) : Sheet :=
  let z := fun (i : Axis) => tariff t b i.1
  let d := Nat.lcm (common a axes) (common z axes)
  ⟨d,axes.filterMap (token d a z)⟩

@[noinline] def book (t : Vec) (U : Cells) :=
  create fun i => (sheet t true (U i),sheet t false (U i))

@[noinline] def fund (v : Values) : Fund :=
  let d := common (entry v) axes
  ⟨d,create fun i => scaled d (entry v i)⟩

def advance (u : Fund) (x : Rat) (k : Int) (q : Term) :=
  let v := entry u.w q.i
  if v = 0 then k else k + max 0 (q.r*x.den - q.t*x.num)*v

def dualPrice (u : Fund) (b : Bool) (s : Sheet) (lam : Rat) :=
  let x := max 0 lam
  let y := s.ts.foldl (advance u x) 0
  x * quota b + (y:Rat)/(s.d*x.den*u.d:Nat)

def value (v : Values) (u : Fund) (w z : Values) (p : Queue.Order × Queue.Order)
    (s : Sheet × Sheet) :=
  let l := Queue.seek v w p.1 (quota true)
  let r := Queue.seek v z p.2 (quota false)
  let x := dualPrice u true s.1 l
  if l = 0 ∧ r = 0 then x else min x (dualPrice u false s.2 r)

abbrev Ledger := Shelf (Sheet × Sheet)

@[noinline] def prices (t : Vec) (p : Queue.Lists) (s : Ledger) (v : Values) :=
  let u := fund v
  let w := Queue.weights t true v
  let z := Queue.weights t false v
  create fun i => value v u w z (entry p i) (entry s i)

@[noinline] def loop (t : Vec) (p : Queue.Lists) (s : Ledger) :
    Nat → Values → List Clip → Prices → List Clip
  | 0,_,bs,_ => bs
  | n+1,c,bs,y =>
    let m := Rolling.stock c y
    let d := Mark.advance y (ask (prices t p s m)) bs
    loop t p s n m d.out.reverse d.total

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  loop t (Queue.lists t U) (book t U) n c bs (sumMass bs)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Hull
