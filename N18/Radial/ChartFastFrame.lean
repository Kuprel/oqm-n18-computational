import N18.Radial.ChartFastPending

namespace N18.Radial.Fast


/-- Terms that depend on the latitude, bias and tilt but not the longitude. -/
structure Frame where
  B : Band
  p : Attitude
  v : Vector
  h : Matrix
  u : Matrix
  w : Matrix
  dz : Vector
  du : Vector
  dw : Vector
  first : Lookup
  next : Lookup

def Row.frame (R : Row) (a : Bool) : Frame :=
  let A := R.L.anchor Word.zero
  let t := R.p.get a
  let B := A.band R.W a t Word.zero R.r
  let h := B.ddh a
  let u := B.ddu a
  let w := B.cross a
  ⟨B,t,at4 (save4 (B.speed a)),diagWith (precalc h) h,diagWith (precalc u) u,
    diagWith (precalc w) w,at4 (save4 B.dz),at4 (save4 (B.du a)),at4 (save4 (B.drift a)),
    lookup R.sw.d A.c (A.t.flip a) Word.zero, lookup R.sw.d B.c (B.off a) Word.zero⟩

def Band.live (B : Band) (v : Vector) (h u : Matrix) (i j : Pair) :=
  let x := (B.spatial i j).add ((B.middle i).prod (v j))
  let y := ((u i j).prod B.z).add (((h i j).prod B.l).prod B.y)
  (x.add ((B.middle j).prod (v i))).add y

def Band.directionsAt (B : Band) (v : Vector) :=
  let m := B.x.normal
  let p := B.u.prod B.l
  let q := B.H.prod B.z
  let c := (p.sub (q.prod B.y)).closer m
  let t := ((B.H.opp.prod B.l).prod B.p).closer m
  let s := (q.sub (p.prod B.y)).closer m
  save4 fun i => ((c.prod (B.w.da i)).add (t.prod (B.w.dp i))).add (s.prod (v i))

def Frame.refresh (F : Frame) (y p x : Word) : Geometry :=
  let B := { F.B with y, p, x }
  let D := B.live F.v F.h F.u
  ⟨B.c,F.next.w,x,B.z,B.u,B.w.dc,F.dw,at4 (B.directionsAt F.v),
    F.dz,F.du,F.w,diagWith (precalc D) D,B.ddz,F.u⟩

def Frame.probe (F : Frame) (A : Anchor) (r y p : Word) : Sample :=
  let x := A.project F.p
  let q := x.near ((r.prod x.normal).add (r.prod r).half)
  ⟨x,F.p.u,F.refresh y p q,{ F.first with route := scan x },{ F.next with route := scan q }⟩

structure RowFrame where
  R : Row
  frames : Two Frame

def Row.freeze (R : Row) : RowFrame := ⟨R, save2 R.frame⟩

def RowFrame.samples (U : RowFrame) (y : Word) :=
  let A := U.R.L.anchor y
  let e := Word.point U.R.W.φ.b
  let z := y.near e
  let p := y.normal.near e
  save2 fun a => (U.frames.get a).probe A U.R.r z p

def RowFrame.actual (U : RowFrame) (y : Word) : Four Int :=
  let R := U.R
  let A := R.L.anchor y
  let S := U.samples y
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a => Corners.mk ((S.get a).value t A.z) ((S.get a).bound t)
  save4 fun g => Corners.charge (x.get g.1).get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

end N18.Radial.Fast
