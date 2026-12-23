import N18.Radial.ChartFirstSpot

namespace N18.Radial.Fast.Refine


/-- Scores for choosing where to bisect, using the two signed lower fields. -/
structure Scores where
  a : Int
  b : Int
  c : Int
  d : Int

namespace Scores
variable (x : Scores)

@[inline] def minimum := min (min x.a x.b) (min x.c x.d)
@[inline] def maximum := max (max x.a x.b) (max x.c x.d)
@[inline] def mixed : Bool := x.minimum < 0 && 0 < x.maximum
@[inline] def rising : Bool := 0 < x.a+x.b+x.c+x.d
@[inline] def dx := (x.a-x.b).natAbs + (x.c-x.d).natAbs
@[inline] def dy := (x.a-x.c).natAbs + (x.b-x.d).natAbs

def positive (y : Scores) : Scores :=
  ⟨max x.a 0 + max y.a 0,max x.b 0 + max y.b 0,max x.c 0 + max y.c 0,max x.d 0 + max y.d 0⟩

def need (y : Scores) (level : Int) : Bool :=
  let z := x.positive y
  z.minimum < level && z.maximum-z.minimum > level/4

def cutting (y : Scores) (level : Int) (extra : Bool) : Option Bool :=
  let xf := x.mixed
  let yf := y.mixed
  if xf || yf then
    if xf && yf then some (decide (x.dx+y.dx ≤ x.dy+y.dy))
    else if xf then some (decide (x.dx ≤ x.dy))
    else some (decide (y.dx ≤ y.dy))
  else if extra && x.need y level then
    if 0 < x.maximum && 0 < y.maximum then some (decide (x.dx+y.dx ≤ x.dy+y.dy))
    else if 0 < x.maximum then some (decide (x.dx ≤ x.dy))
    else some (decide (y.dx ≤ y.dy))
  else none

end Scores

namespace Quad
variable {n : Nat}

def scores (q : Quad) (b : Bool) : Scores :=
  ⟨(q.corner false false).signed.get b,(q.corner false true).signed.get b,
    (q.corner true false).signed.get b,(q.corner true true).signed.get b⟩

def cut (q : Quad) (extra : Bool) :=
  let level := if (q.corner false false).data.first.val < 16 then Word.unit/80 else Word.unit/1550
  (q.scores false).cutting (q.scores true) level extra

def signs (q : Quad) :=
  let x := (q.scores false).rising
  let y := (q.scores true).rising
  fun b : Bool => if b then y else x

def process (extra : Bool) (V : Sheet (n+1)) :
    Nat → Spacing → Quad → Book (n+1) → Book (n+1)
  | 0,W,q,B => q.settle W q.signs V B
  | depth+1,W,q,B =>
    match q.cut extra with
    | none => q.settle W q.signs V B
    | some along =>
      let m := q.midline along
      let C := process extra V depth (W.branch along false) (q.branch m along false) B
      process extra V depth (W.branch along true) (q.branch m along true) C

end Quad

end N18.Radial.Fast.Refine
