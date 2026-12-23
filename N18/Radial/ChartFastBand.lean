import N18.Radial.ChartFastAnchor

namespace N18.Radial.Fast


def memo {A : Type} (f : Pair → A) : Pair → A :=
  let n := f (false,false)
  let s := f (false,true)
  let p := f (true,false)
  let q := f (true,true)
  fun i => if i.1 then if i.2 then q else p else if i.2 then s else n

def diagonal (f : Matrix) : Matrix :=
  let k := memo (fun i => f i i)
  fun i j => if i = j then k i else f i j

namespace Band
variable (B : Band) (a : Bool)

def dt (i : Pair) := B.r.prod (B.w.dt i)

def dr (i : Pair) := B.t.opp.prod (B.w.dt i)

def dz (i : Pair) := B.l.prod (B.w.da i)

def ddt (i j : Pair) := B.t.opp.prod ((B.w.dt i).prod (B.w.dt j))

def ddr (i j : Pair) := B.r.opp.prod ((B.w.dt i).prod (B.w.dt j))

def ddz (i j : Pair) := B.z.opp.prod ((B.w.da i).prod (B.w.da j))

def dg (i : Pair) := (B.c.prod (B.w.dc i)).opp.prod B.ig

def ddg (i j : Pair) :=
  ((B.w.dc i).prod (B.w.dc j)).opp.prod ((B.ig.prod B.ig).prod B.ig)

def off := B.t.flip a

def drift (i : Pair) := (B.c.flip a).prod (B.dt i)

def den (i : Pair) := ((B.w.dc i).prod (B.off a)).add (B.drift a i)

def cross (i j : Pair) :=
  let p := ((B.w.dc i).prod (B.w.dt j)).add ((B.w.dc j).prod (B.w.dt i))
  ((B.r.prod p).sub ((B.c.prod B.t).prod ((B.w.dt i).prod (B.w.dt j)))).flip a

def speed (i : Pair) :=
  (((((B.r.flip a).prod (B.w.dc i)).prod B.ig).add (B.g.prod (B.w.dt i))).prod B.inv)

def du (i : Pair) := B.H.prod (B.speed a i)

def dh (i : Pair) := B.u.opp.prod (B.speed a i)

def climb := ((B.u.prod B.l).sub ((B.H.prod B.z).prod B.y)).closer B.x.normal

def turn := ((B.H.opp.prod B.l).prod B.p).closer B.x.normal

def spin := ((B.H.prod B.z).sub ((B.u.prod B.l).prod B.y)).closer B.x.normal

def dx (i : Pair) :=
  ((B.climb.prod (B.w.da i)).add (B.turn.prod (B.w.dp i))).add (B.spin.prod (B.speed a i))

def bend (i j : Pair) :=
  let A := ((B.ddg i j).prod B.r).add ((B.dg i).prod (B.dr j))
  ((A.add ((B.dg j).prod (B.dr i))).add (B.g.prod (B.ddr i j))).flip a

def curve (A : Word) (g : Vector) (i j : Pair) (n : Word) :=
  (((n.sub (A.prod (B.cross a i j))).sub ((g i).prod (B.den a j))).sub
    ((g j).prod (B.den a i))).prod B.inv

def ddu (i j : Pair) := B.curve a B.u (B.du a) i j ((B.ddt i j).flip a)

def ddh (i j : Pair) := B.curve a B.H (B.dh a) i j (B.bend a i j)

def spatial (i j : Pair) :=
  let da := B.w.da
  let dp := B.w.dp
  let u := B.x.opp.prod ((da i).prod (da j))
  let v := ((B.H.prod B.z).prod B.p).prod (((da i).prod (dp j)).add ((da j).prod (dp i)))
  (u.add v).sub (((B.H.prod B.l).prod B.y).prod ((dp i).prod (dp j)))

def middle (i : Pair) :=
  let u := (B.H.prod B.l).add ((B.u.prod B.z).prod B.y)
  (u.prod (B.w.da i)).add (((B.u.prod B.l).prod B.p).prod (B.w.dp i))

def axial (i j : Pair) :=
  ((B.ddu a i j).prod B.z).add (((B.ddh a i j).prod B.l).prod B.y)

def ddx (i j : Pair) :=
  let u := (B.spatial i j).add ((B.middle i).prod (B.speed a j))
  (u.add ((B.middle j).prod (B.speed a i))).add (B.axial a i j)

def directions :=
  let m := B.x.normal
  let p := B.u.prod B.l
  let q := B.H.prod B.z
  let c := (p.sub (q.prod B.y)).closer m
  let t := ((B.H.opp.prod B.l).prod B.p).closer m
  let s := (q.sub (p.prod B.y)).closer m
  memo fun i => ((c.prod (B.w.da i)).add (t.prod (B.w.dp i))).add (s.prod (B.speed a i))

end Band

structure Geometry where
  c : Word
  w : Word
  x : Word
  z : Word
  u : Word
  dc : Vector
  dw : Vector
  dx : Vector
  dz : Vector
  du : Vector
  ddw : Matrix
  ddx : Matrix
  ddz : Matrix
  ddu : Matrix

def Band.geometry (B : Band) (a : Bool) : Geometry where
  c := B.c
  w := B.off a
  x := B.x
  z := B.z
  u := B.u
  dc := B.w.dc
  dw := memo (B.drift a)
  dx := B.directions a
  dz := memo (B.dz)
  du := memo (B.du a)
  ddw := diagonal (B.cross a)
  ddx := diagonal (B.ddx a)
  ddz := diagonal (B.ddz)
  ddu := diagonal (B.ddu a)

end N18.Radial.Fast
