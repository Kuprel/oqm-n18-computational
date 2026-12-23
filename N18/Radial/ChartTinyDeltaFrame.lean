import N18.Radial.ChartTinyDeltaAngle

namespace N18.Radial.TinyNative.Delta
open N18.Radial.Fast


structure Base where
  c : Word
  t : Word
  ik : Word
  h : Word
  w : Word

def base (c t : Word) : Base :=
  let u := c.normal.prod t.normal
  let ik := (c.prod t.normal).normal.positive
  ⟨c,t,ik,t.prod ik,u.prod ik⟩

structure BandData where
  k : Kind
  b : Bool
  pos : Bool
  a : Arc

def BandData.shift (B : BandData) (l u : Rat) :=
  ((encode B.k.root).add ((Cap.envelope l u).flip B.pos)).clamp

structure Position where
  f : Word
  z : Word
  e : Word
  num : Word
  side : Word
  raw : Word

def fold (z : Word) := if 0 < z.a then Word.one else if z.b < 0 then Word.one.opp else Word.one.sym

def project (g : Base) (w : Word) (x : Word) : Position :=
  let f := (x.prod g.ik).clamp
  let v := f.normal.prod w
  let Z := (g.h.prod f).add (g.w.prod v)
  let X := (g.w.prod f).sub (g.h.prod v)
  let e := fold Z
  ⟨f,(e.prod Z).clamp,e,X,v,Z⟩

def sweepAt (g : Base) (B : BandData) (l u : Rat) :=
  project g B.a.lon (B.shift l u)

namespace Position

def angle (P : Position) :=
  let d := Word.one.sub (P.z.prod P.z)
  if 0 < d.a then ((P.num.prod P.num).prod d.positive).clamp else Word.one.clamp.hull Word.zero

def weights (P : Position) :=
  let v := P.angle
  Weights.mk (rat v.a) (rat v.b)

def roof (P : Position) (D : Key → Node) (B : BandData) : Vec :=
  crest D B.k.straight B.b (rat P.z.a) (rat P.z.b)

def mask (P : Position) (D : Key → Node) (g : Base) (B : BandData) (l u : Rat) :=
  let v := stash (P.roof D B)
  make v.val P.weights (amounts (ratios P.f P.z) B.a g.ik (u-l))

end Position

def exposure (D : Key → Node) (g : Base) (B : BandData) (l u : Rat) :=
  (sweepAt g B l u).mask D g B l u

end N18.Radial.TinyNative.Delta
