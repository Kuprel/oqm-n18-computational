import N18.Radial.ChartTinyDeltaBoard

namespace N18.Radial.TinyNative.Delta


namespace Quick

def empty : Prices := Vector.replicate 22 (Vector.replicate 3 0)

def pay (xs : Prices) (v : Row Int) (c : Key × Int) : Prices :=
  let row := xs.get c.1
  xs.set c.1.val (Vector.ofFn fun j => row.get j + c.2 * v.get j) c.1.isLt

def accumulate (xs : Prices) (b : Clip) : Prices :=
  let v := Vector.ofFn fun j => b.k.mass.get j * b.f
  b.k.caps.foldl (fun y h => pay y v h) xs

@[noinline] def sumMass (bs : List Clip) : Prices := bs.foldl accumulate empty

def fastStock (c : Values) (bs : List Clip) :=
  let y := sumMass bs
  create fun i => min (entry c i) (((entry y i : Int):Rat)/cube)

def runPeel (t : Vec) (U : Cells) : Nat → Values → List Clip → List Clip
  | 0,_,bs => bs
  | n+1,c,bs =>
    let m := fastStock c bs
    let p := ask (cost t U m)
    runPeel t U n m (prune p bs)

end Quick

end N18.Radial.TinyNative.Delta
