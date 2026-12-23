import N18.Radial.ChartMidRolling

namespace N18.Radial.TinyNative.Delta.Quick.Incremental

abbrev Change := Axis × Rat

def changed (u v : Values) (k : Key) (j : Fin 3) : List Change :=
  let x := (u.get k).get j
  let y := (v.get k).get j
  if y = x then []
  else
    let d := y - x
    [((k,true,j),d),((k,false,j),d)]

@[noinline] def changes (u v : Values) : List Change :=
  (List.finRange 22).flatMap fun k =>
    changed u v k 0 ++ changed u v k 1 ++ changed u v k 2

def adjust (ds : List Change) (f : Axis → Rat) :=
  (ds.map fun d => f d.1 * d.2).sum

def coefficient (t : Vec) (b : Bool) (a : Axis → Rat) (x : Rat) (j : Axis) :=
  max 0 (a j - x*tariff t b j.1)

structure Quote where
  lambda : Rat
  price : Rat

def quote (t : Vec) (b : Bool) (v : Values) (a : Axis → Rat) : Quote :=
  let lam := proposal t b v a
  ⟨lam,dual t b v a lam⟩

/-- With a fixed multiplier, a change in cost is linear in the change of capacity. -/
def reprice (t : Vec) (b : Bool) (v : Values) (a : Axis → Rat)
    (prev : Quote) (ds : List Change) : Quote :=
  let lam := proposal t b v a
  if lam = prev.lambda then
    ⟨lam,prev.price + adjust ds (coefficient t b a (max 0 lam))⟩
  else ⟨lam,dual t b v a lam⟩

abbrev Journal := Shelf (Quote × Quote)

@[noinline] def fresh (t : Vec) (U : Cells) (v : Values) : Journal :=
  create fun i => (quote t true v (U i),quote t false v (U i))

@[noinline] def refresh (t : Vec) (U : Cells) (u : Values) (q : Journal) (v : Values) : Journal :=
  let ds := changes u v
  create fun i =>
    let w := entry q i
    (reprice t true v (U i) w.1 ds,reprice t false v (U i) w.2 ds)

@[noinline] def pay (q : Journal) := create fun i =>
  let w := entry q i
  min w.1.price w.2.price

@[noinline] def loop (t : Vec) (U : Cells) :
    Nat → Values → List Clip → Prices → (Values → Journal) → List Clip
  | 0,_,bs,_,_ => bs
  | n+1,c,bs,y,next =>
    let m := Rolling.stock c y
    let q := next m
    let p := ask (pay q)
    let d := Rolling.advance y p bs
    loop t U n m d.out.reverse d.total (refresh t U m q)

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  loop t U n c bs (sumMass bs) (fresh t U)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Incremental
