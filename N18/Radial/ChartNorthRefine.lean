import N18.Radial.ChartFirstBisect

namespace N18.Radial.Fast.Refine

abbrev Floor := Two Int

def Floor.branch (d : Floor) (a s : Bool) : Floor :=
  if a then save2 fun u => if u = s then d.get u else (d.f+d.t)/2
  else d

namespace Quad
variable (q : Quad)

/-- A branch is kept over the entire subrectangle if all four
enclosures are nonnegative. -/
def keep (a : Bool) : Bool := decide (0 ≤ (q.scores a).minimum)

def swap (d : Floor) : Bool :=
  let f := q.keep
  let test (u v : Bool) :=
    let p := q.corner u v
    decide (p.charge f < d.get u - p.fee)
  test false false || test false true || test true false || test true true

variable {n : Nat} (V : Sheet (n+1))

def fromFloor (W : Spacing) (d : Floor) (B : Book (n+1)) :=
  let w := save2 W.weight
  issue V (fun u v => (q.corner u v).weight (w.get u))
    (fun u v => d.get u - (q.corner u v).fee) B

def pick (W : Spacing) (d : Floor) (B : Book (n+1)) :=
  if q.swap d then q.fromFloor V W d B else q.settle W q.keep V B

def cover : Nat → Spacing → Floor → Quad → Book (n+1) → Book (n+1)
  | 0,W,d,q,B => q.pick V W d B
  | depth+1,W,d,q,B =>
    match q.cut false with
    | none => q.pick V W d B
    | some a =>
      let mid := q.midline a
      let C := cover depth (W.branch a false) (d.branch a false) (q.branch mid a false) B
      cover depth (W.branch a true) (d.branch a true) (q.branch mid a true) C

end Quad
end N18.Radial.Fast.Refine
