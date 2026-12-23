import N18.Radial.ChartFastSheet

namespace N18.Radial.Fast


structure Two (A : Type) where
  t : A
  f : A

@[noinline] def save2 {A : Type} (f : Bool → A) : Two A := ⟨f true,f false⟩

@[inline] def Two.get {A : Type} (x : Two A) (b : Bool) := if b then x.t else x.f

abbrev Four (A : Type) := Two (Two A)

@[noinline] def save4 {A : Type} (f : Pair → A) : Four A :=
  save2 fun i => save2 fun j => f (i,j)

@[inline] def at4 {A : Type} (v : Four A) (i : Pair) := (v.get i.1).get i.2

def diagWith (k : Four Word) (f : Matrix) : Matrix :=
  fun i j => if i = j then at4 k i else f i j

@[noinline] def precalc (f : Matrix) := save4 (fun i => f i i)

def Band.packedDirections (B : Band) (a : Bool) :=
  let m := B.x.normal
  let p := B.u.prod B.l
  let q := B.H.prod B.z
  let c := (p.sub (q.prod B.y)).closer m
  let t := ((B.H.opp.prod B.l).prod B.p).closer m
  let s := (q.sub (p.prod B.y)).closer m
  save4 fun i => ((c.prod (B.w.da i)).add (t.prod (B.w.dp i))).add (s.prod (B.speed a i))

def Band.cached (B : Band) (a : Bool) : Geometry :=
  let V := B.packedDirections a
  let d := B.ddx a
  let u := B.ddu a
  let e := precalc d
  let g := precalc u
  ⟨B.c,B.off a,B.x,B.z,B.u,B.w.dc,at4 (save4 (B.drift a)),at4 V,
    at4 (save4 B.dz),at4 (save4 (B.du a)),B.cross a,
    diagWith e d, B.ddz,diagWith g u⟩

def snapshot (A : Anchor) (W : Sizes) (a : Bool) (d : Word) (p : Attitude) (r : Word) :=
  let x := A.project p
  let G := (A.band W a p x r).cached a
  Sample.mk x p.u G (lookup d A.c (A.t.flip a) x) (lookup d G.c G.w G.x)

def Sweep.store (F : Sweep) : Sweep :=
  ⟨F.d,(save2 F.source).get, at4 (save4 F.rates), at4 (save4 F.delta)⟩

structure Row where
  sw : Sweep
  top : Bool
  L : Line
  W : Sizes
  p : Two Attitude
  r : Word

def Sweep.row (F : Sweep) (top : Bool) (L : Line) (W : Sizes) : Row :=
  let A := L.anchor Word.zero
  ⟨F,top,L,W,save2 A.attitude,A.reach W⟩

def Row.actual (R : Row) (y : Word) : Four Int :=
  let A := R.L.anchor y
  let S := save2 fun a => snapshot A R.W a R.sw.d (R.p.get a) R.r
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a => Corners.mk ((S.get a).value t A.z) ((S.get a).bound t)
  save4 fun g => Corners.charge (x.get g.1).get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

end N18.Radial.Fast
