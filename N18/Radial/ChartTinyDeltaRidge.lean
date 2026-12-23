import N18.Radial.ChartTinyDeltaBeam

namespace N18.Radial.TinyNative.Delta
open N18.Radial.Fast


def raised (x : Rat) : Rat := toQ (-(-x * scale).floor)

def BandData.dir (b : BandData) : Bool :=
  if b.k = .half then !b.b else b.b

/-- The radial branch and the angular displacement are bounded
separately to keep the intercept error independent of radial length. -/
def ridge (g : Base) (b : BandData) (l u : Rat) : Beam :=
  let x := b.shift l u
  let P := project g b.a.lon x
  let J := (g.c.prod g.t.normal).prod g.ik
  let e := (P.e.flip b.dir).prod g.c
  let a := Word.one.add ((e.prod g.t).flip b.pos)
  let v := (g.t.prod (x.prod (J.prod J))).add (g.w.prod P.side)
  let k := e.prod v
  ⟨rat a.a,rat k.a⟩

def Beam.breakpoint (L : Beam) (l u : Rat) :=
  if 0 < L.slope then min u (max l (raised (-L.bias/L.slope))) else u

def Beam.times (L : Beam) (v : Rat) : Beam := ⟨v*L.slope,v*L.bias⟩

def firstY (g : Base) (b : BandData) (l u : Rat) :=
  if b.north then l else (ridge g b l u).breakpoint l u

def cutLoss (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) : List Block :=
  let f := firstY g b l u
  if l < f then [⟨exposure D g b l f,0,0,1⟩] else []

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : List Block :=
  if b.north then [assess D r g p b l u]
  else
    let L := ridge g b l u
    let f := L.breakpoint l u
    if f < u then
      let e := exposure D g b f u
      [(L.times (lead r g b l u)).block e f u]
    else []

end N18.Radial.TinyNative.Delta
