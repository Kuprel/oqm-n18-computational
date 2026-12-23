import N18.Radial.ChartMidForest

namespace N18.Radial.Fast.Refine.Latitude.Pith

open Till (Corner Panel Note scores)

@[inline] def ascend (a b c d : Int) :=
  if a < b then decide (d ≤ a) || decide (b ≤ c) || decide (d ≤ c)
  else decide (a ≤ b) || decide (a ≤ d) || decide (c ≤ b) || decide (c ≤ d)

/-- The two sums of unsigned differences can only be strictly
ordered against this axis when the columns have disjoint ranges. -/
def axis (q : @& Panel) (a b : Bool) :=
  let p := a && Signal.pos q false
  let r := b && Signal.pos q true
  if p then
    if r then
      let x := scores q false
      let y := scores q true
      some (decide (x.dx+y.dx ≤ x.dy+y.dy))
    else some (ascend q.f.f.f q.f.t.f q.t.f.f q.t.t.f)
  else if r then some (ascend q.f.f.t q.f.t.t q.t.f.t q.t.t.t)
  else none

@[inline] def mean (x y : Int) := if x = 0 ∧ y = 0 then 0 else Spot.mean x y

def middle (x y : @& Corner) : Corner :=
  if h : x.a.valid = true ∧ y.a.valid = true ∧ x.b.valid = true ∧ y.b.valid = true then
    ⟨x.w,Timber.average x.a y.a,Timber.average x.b y.b,
      (x.t+y.t)/2,(x.f+y.f)/2,mean x.fee y.fee,Till.avg_good x y h⟩
  else Till.lift (Plain.middle x.view y.view)

def line (q : @& Panel) (a : Bool) : Two Corner :=
  if a then ⟨middle q.f.t q.t.t,middle q.f.f q.t.f⟩
  else ⟨middle q.t.f q.t.t,middle q.f.f q.f.t⟩

@[inline] def charge (a b : Bool) (p : @& Corner) :=
  if a then if b then p.f+p.t else p.f
  else if b then p.t else 0

@[inline] def bill (a b : Bool) (p : @& Corner) :=
  let s := charge a b p
  if p.fee = 0 then s else s - p.fee

end N18.Radial.Fast.Refine.Latitude.Pith
