import N18.Radial.ChartTinyDeltaRoute

namespace N18.Radial.TinyNative.Delta


def roundValues (p : Values) : Values := create fun i => raised (entry p i)

def Block.near (b : Block) (p : Values) :=
  min b.frac (raised (b.limit p))

def Block.shorten (b : Block) (p : Values) : Option Block :=
  let f := b.near p
  if 0 < f then some {b with frac := f} else none

def cull (p : Values) (bs : List Block) := bs.filterMap fun b => b.shorten p

def retreat (t : Vec) (U : Cells) :
    Nat → Values → List Block → List Block
  | 0,_,bs => bs
  | n+1,c,bs =>
    let m := update c bs
    let v := roundValues (cost t U m)
    retreat t U n m (cull v bs)

end N18.Radial.TinyNative.Delta
