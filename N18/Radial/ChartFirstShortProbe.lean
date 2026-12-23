import N18.Radial.ChartFirstShortRead

namespace N18.Radial.Fast.ShortProduct

/-- The trial value is used only when exact integer products certify it. -/
def checkRoot (n k : Nat) :=
  if k*k ≤ n ∧ n < (k+1)*(k+1) then k else n.sqrt

def root (x : Int) : Int :=
  let k := (x.toNat.toUInt64.toFloat * (2199023255552 : UInt64).toFloat).sqrt.toUInt64.toNat
  checkRoot (x*Word.unit).toNat k

def normal (a : Word) :=
  let v := Word.one.sub (mul a a)
  (Word.pack (root (max 0 v.a)) (root v.b + 1)).clamp

def project (A : Anchor) (d : Attitude) :=
  ((mul d.u A.z).add (mul (mul d.H A.l) A.y)).intersect Word.one.sym

def nearbyX (x r : Word) :=
  x.near ((mul r (normal x)).add (mul r r).half)

def factor (x y : Word) :=
  if x.isZero || y.isZero then Word.zero else mul x y

def directions (B : Band) (v : Vector) :=
  let m := normal B.x
  let p := mul B.u B.l
  let q := mul B.H B.z
  let c := (p.sub (mul q B.y)).closer m
  let t := (mul (mul B.H.opp B.l) B.p).closer m
  let s := (q.sub (mul p B.y)).closer m
  save4 fun i => ((factor c (B.w.da i)).add (factor t (B.w.dp i))).add (factor s (v i))

def curve (B : Band) (v : Vector) (h u : Matrix) :=
  let sx := B.x.opp
  let sy := mul (mul B.H B.l) B.y
  let sz := mul (mul B.H B.z) B.p
  let a := (mul B.H B.l).add (mul (mul B.u B.z) B.y)
  let b := mul (mul B.u B.l) B.p
  save4 fun i =>
    let da := B.w.da i
    let dp := B.w.dp i
    let z := factor da dp
    let k := ((factor sx (factor da da)).add (factor sz (z.add z))).sub (factor sy (factor dp dp))
    let t := factor ((factor a da).add (factor b dp)) (v i)
    let r := (factor (u i i) B.z).add (factor (factor (h i i) B.l) B.y)
    ((k.add t).add t).add r

def refresh (F : Frame) (y p x : Word) : Geometry :=
  let B := { F.B with y, p, x }
  let D := B.live F.v F.h F.u
  ⟨B.c,F.next.w,x,B.z,B.u,B.w.dc,F.dw,at4 (directions B F.v),
    F.dz,F.du,F.w,diagWith (curve B F.v F.h F.u) D,B.ddz,F.u⟩

def probe (F : Frame) (A : Anchor) (r y p : Word) : Sample :=
  let x := project A F.p
  let q := nearbyX x r
  ⟨x,F.p.u,refresh F y p q,{ F.first with route := scan x },{ F.next with route := scan q }⟩

def samples (U : RowFrame) (y ny : Word) :=
  let A := U.R.L.anchor y
  let e := Word.point U.R.W.φ.b
  let z := y.near e
  let p := ny.near e
  save2 fun a => probe (U.frames.get a) A U.R.r z p

def totals (U : RowFrame) (J : Edges.Store) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := samples U y ny
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (value t M.atVertex A.z M.u) (bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g => Corners.charge (x.get g.1).get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      cache fun k => totals row J (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct
