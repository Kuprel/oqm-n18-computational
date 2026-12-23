import N18.Radial.ChartFastTree

namespace N18.Radial.Fast


structure Ends where
  p : Word
  q : Word

def ends (d c w : Word) : Ends :=
  let a := c.prod d
  ⟨Word.one.sub a, a.add (c.prod w)⟩

def Ends.apply (e : Ends) (p q : Word) := (e.p.prod p).add (e.q.prod q)

structure Lookup where
  left : Ends
  right : Ends
  route : Scan
  w : Word

def lookup (d c w x : Word) : Lookup :=
  ⟨ends d (Word.point c.a) w, ends d (Word.point c.b) w, scan x, w⟩

structure Duo where
  base : Table
  dest : Table

structure Values where
  mix : Word
  dest : Word

def readPair (t : Duo) (u : Lookup) (fine : Bool) : Values :=
  let l := t.base.query fine u.route
  let r := t.dest.query fine u.route
  ⟨(u.left.apply l r).hull (u.right.apply l r),r⟩

structure Library where
  val : Duo
  dx : Duo
  dxx : Duo
  dc : Table
  dcx : Table

structure Partials where
  v : Word
  x : Word
  xx : Word
  c : Word
  cx : Word
  w : Word
  wx : Word

def Lookup.adjust (l : Lookup) (t : Table) (v : Values) :=
  (t.query false l.route).add (l.w.prod v.dest)

def Library.read (t : Library) (l : Lookup) : Partials :=
  let u := readPair t.val l false
  let v := readPair t.dx l false
  let z := readPair t.dxx l false
  ⟨u.mix,v.mix,z.mix,l.adjust t.dc u,l.adjust t.dcx v,u.dest,v.dest⟩

structure Triple (A : Type) where
  base : A
  lat : A
  axis : A

def Triple.sample (t : Triple Library) (l : Lookup) :=
  Triple.mk (t.base.read l) (t.lat.read l) (t.axis.read l)

def Triple.hull (p : Triple Partials) (z u : Word) (f : Partials → Word) :=
  ((f p.base).add (z.prod (f p.lat))).add (u.prod (f p.axis))

def Triple.bounds (p : Triple Partials) (z u : Word) : Partials :=
  ⟨p.hull z u Partials.v,p.hull z u Partials.x,p.hull z u Partials.xx,
   p.hull z u Partials.c,p.hull z u Partials.cx,p.hull z u Partials.w,
   p.hull z u Partials.wx⟩

def Triple.value (t : Triple Library) (l : Lookup) (z u : Word) :=
  let read (a : Library) := (readPair a.val l true).mix
  ((read t.base).add (z.prod (read t.lat))).add (u.prod (read t.axis))

end N18.Radial.Fast
