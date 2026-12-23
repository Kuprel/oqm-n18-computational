import N18.Radial.ChartFastRead

namespace N18.Radial.Fast


abbrev Pair := Bool × Bool
abbrev Vector := Pair → Word
abbrev Matrix := Pair → Pair → Word

structure Sizes where
  c : Word
  θ : Word
  α : Word
  φ : Word

def gate (i j : Pair) (v : Word) := if i = j then v else Word.zero

namespace Sizes

variable (s : Sizes)

@[inline] def dc (i : Pair) := gate i (false,false) s.c
@[inline] def dt (i : Pair) := gate i (false,true) s.θ
@[inline] def da (i : Pair) := gate i (true,false) s.α
@[inline] def dp (i : Pair) := gate i (true,true) s.φ

def travel :=
  let x := Word.scale 100 ((Word.point s.c.b).add (Word.point s.θ.b))
  Word.pack (x.a/93) (-((-x.b)/93))

end Sizes

structure Anchor where
  c : Word
  t : Word
  z : Word
  l : Word
  y : Word

structure Band where
  w : Sizes
  c : Word
  t : Word
  z : Word
  l : Word
  y : Word
  r : Word
  p : Word
  g : Word
  ig : Word
  inv : Word
  u : Word
  H : Word
  x : Word

structure Attitude where
  u : Word
  H : Word
  r : Word

namespace Anchor
variable (A : Anchor) (W : Sizes) (a : Bool)

def wide : Anchor where
  c := A.c.near (Word.point W.c.b)
  t := (A.t.near (Word.point W.θ.b)).clamp
  z := (A.z.near (Word.point W.α.b)).clamp
  l := (A.l.near (Word.point W.α.b)).clamp
  y := A.y.near (Word.point W.φ.b)

def inv := (Word.one.add ((A.c.flip a).prod A.t)).positive

def attitude : Attitude :=
  let i := A.inv a
  let r := A.t.normal
  ⟨(A.c.add (A.t.flip a)).prod i, ((A.c.normal.flip a).prod r).prod i, r⟩

def project (d : Attitude) :=
  (((d.u.prod A.z).add ((d.H.prod A.l).prod A.y))).intersect Word.one.sym

def reach :=
  let da := Word.point W.α.b
  let dp := (Word.point (A.wide W).l.b).prod (Word.point W.φ.b)
  W.travel.add ((da.prod da).add (dp.prod dp)).sqrt0

def band (d : Attitude) (x r : Word) : Band :=
  let J := A.wide W
  let g := J.c.normal
  let v := W.travel
  ⟨W,J.c,J.t,J.z,J.l,J.y,(d.r.near (Word.point W.θ.b)).clamp,
   A.y.normal.near (Word.point W.φ.b),g,g.positive,J.inv a,
   d.u.near v,d.H.near v,x.near ((r.prod x.normal).add (r.prod r).half)⟩

end Anchor
end N18.Radial.Fast
