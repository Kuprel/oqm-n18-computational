import N18.Radial.ChartFirstInlandHull

namespace N18.Radial.TinyNative.Delta.Quick.Passage

/-- A packet can bypass a price update exactly while every entry exceeds its floor. -/
inductive Section where
  | lock (bs : List Clip)
  | openOne (b : Clip)

def sure (q : Prices) (b : Clip) :=
  match b.k.caps with
  | [i,j] => decide (b.l ≤ b.u ∧ 0 ≤ i.2 ∧ 0 ≤ j.2 ∧ 0 < b.f ∧ 0 ≤ b.k.x ∧ b.k.x ≤ radix) &&
    Mark.paid q b i j
  | _ => false

def add (q : Prices) (b : Clip) (ys : List Section) :=
  if sure q b then
    match ys with
    | .lock xs :: ys => .lock (b::xs) :: ys
    | ys => .lock [b] :: ys
  else .openOne b :: ys

@[noinline] def group (q : Prices) (bs : List Clip) := bs.foldr (add q) []

def unroll : Section → List Clip
  | .lock xs => xs
  | .openOne b => [b]

@[noinline] def flatten (ys : List Section) := ys.flatMap unroll

structure Stage where
  total : Prices
  out : List Section

def update (p : Prices) (B : Slopes.Book) (t : Bounds.Table) (d : Stage) : Section → Stage
  | .lock xs => ⟨d.total,.lock xs::d.out⟩
  | .openOne b =>
    let f := Mark.fraction p B t b
    if 0 < f then
      if b.f = f then ⟨d.total,.openOne b::d.out⟩
      else ⟨accumulate d.total {b with f := f-b.f},.openOne {b with f := f}::d.out⟩
    else ⟨accumulate d.total {b with f := -b.f},d.out⟩

@[noinline] def advance (m : Prices) (p : Prices) (xs : List Section) :=
  xs.foldl (update p (Slopes.book p) (Bounds.table p)) ⟨m,[]⟩

@[noinline] def supports (q p : Prices) :=
  every fun i => decide (0 ≤ entry p i ∧ entry q i ≤ entry p i)

@[noinline] def lower (p : Prices) := create fun i => entry p i * 5 / (8:Int)


@[noinline] def runStage (t : Vec) (L : Queue.Lists) (S : Hull.Ledger) :
    Nat → Values → List Section → Prices → Prices → List Clip
  | 0,_,xs,_,_ => flatten xs
  | n+1,c,xs,y,q =>
    let m := Rolling.stock c y
    let p := ask (Hull.prices t L S m)
    if supports q p then
      let d := advance y p xs
      runStage t L S n m d.out.reverse d.total q
    else
      let d := Mark.advance y p (flatten xs)
      let w := lower p
      runStage t L S n m (group w d.out.reverse) d.total w

@[noinline] def enter (t : Vec) (L : Queue.Lists) (S : Hull.Ledger) (delay : Nat) :
    Nat → Values → List Clip → Prices → List Clip
  | 0,_,bs,_ => bs
  | n+1,c,bs,y =>
    let m := Rolling.stock c y
    let p := ask (Hull.prices t L S m)
    let d := Mark.advance y p bs
    if n ≤ delay then
      let w := lower p
      runStage t L S n m (group w d.out.reverse) d.total w
    else enter t L S delay n m d.out.reverse d.total

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  enter t (Queue.lists t U) (Hull.book t U) (n*3/4) n c bs (sumMass bs)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Passage
