import N18.Radial.ChartTinyDeltaFrame

namespace N18.Radial.TinyNative.Delta
open N18.Radial.Fast


structure Rates where
  p : Book
  q : Book
  d : Word

def BandData.flag (b : BandData) : Bool :=
  Cap.turn ⟨b.k,b.b,b.pos,[]⟩

def BandData.north (b : BandData) := b.k.straight && b.b

def quoteAt (r : Rates) (g : Base) (b : BandData) (x z : Word) (e a : Bool) : Rat :=
  let E := Word.one.flip e
  let I := (Word.one.add ((g.c.flip a).prod g.t)).positive
  let X := ((x.add (((E.prod g.c).prod z))).prod I).intersect Word.one.sym
  let U := (g.c.add (g.t.flip a)).prod I
  let M := (Word.one.sub (g.c.prod r.d)).prod I
  let L := Cap.mix (r.p.pick b.k) (r.q.pick b.k) b.k X z U E M
  rat L.a

def toll (r : Rates) (g : Base) (b : BandData) (l u : Rat) (e : Bool) : Rat :=
  let x := b.shift l u
  let t := project g b.a.lon x
  let ask := quoteAt r g b x t.z e
  max 0 (if 0 < t.e.a then ask e else if t.e.b < 0 then ask (!e)
    else min (ask e) (ask (!e)))

def lead (r : Rates) (g : Base) (b : BandData) (l u : Rat) :=
  toll r g b l u b.flag

def follow (r : Rates) (g : Base) (b : BandData) (l u : Rat) :=
  toll r g b l u (!b.flag)

end N18.Radial.TinyNative.Delta
