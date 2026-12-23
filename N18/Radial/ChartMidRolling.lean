import N18.Radial.ChartMidSecantPrice

namespace N18.Radial.TinyNative.Delta.Quick.Rolling

def budgetAt (x y : Int) (B : Slopes.Book) (cs : List (Key × Int)) :=
  let quote := fun (i : Key) => Slopes.priceAt x y (B.get i)
  match cs with
  | [i,j] =>
    let u := quote i.1
    let v := quote j.1
    let a := min (min (100*cube) u) v
    let b := max (max 0 u) v
    min (radix*b) (radix*a+(i.2*(u-a)+j.2*(v-a)))
  | _ => Quick.budget (cs.map fun (k : Key × Int) => (k.2,quote k.1))

def upper (k : Basis) (B : Slopes.Book) := upDiv (budgetAt k.x k.y B k.caps) cube

structure Stage where
  total : Prices
  out : List Clip

/-- Keep the accumulated totals and debit just the change in a clip's fraction. -/
def update (B : Slopes.Book) (d : Stage) (b : Clip) : Stage :=
  let f := cutAt b.l b.u b.f (upper b.k B)
  if 0 < f then
    if b.f = f then ⟨d.total,b::d.out⟩
    else ⟨accumulate d.total {b with f := f-b.f},{b with f := f}::d.out⟩
  else ⟨accumulate d.total {b with f := -b.f},d.out⟩

@[noinline] def advance (m : Prices) (p : Prices) (bs : List Clip) :=
  bs.foldl (update (Slopes.book p)) ⟨m,[]⟩

def stock (c : Values) (y : Prices) :=
  create fun i => min (entry c i) (((entry y i : Int):Rat)/cube)

@[noinline] def repeatStep (t : Vec) (U : Cells) : Nat → Values → List Clip → Prices → List Clip
  | 0,_,bs,_ => bs
  | n+1,c,bs,y =>
    let m := stock c y
    let p := ask (cost t U m)
    let d := advance y p bs
    repeatStep t U n m d.out.reverse d.total

@[noinline] def runPeel (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :=
  repeatStep t U n c bs (sumMass bs)

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

end N18.Radial.TinyNative.Delta.Quick.Rolling
