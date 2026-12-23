import N18.Radial.ChartFirstFused

namespace N18.Radial.Fast.ShortProduct.Fused
open Refine

def run : Tree → Route → Word
  | .leaf _ p,d => eval d.here.clamp p
  | .node v l r,d =>
    match d with
    | .stop x => Tree.direct true (.node v l r) x
    | .full _ => v
    | .left _ e => run l e
    | .right _ e => run r e
    | .both _ a b => (run l a).hull (run r b)

def negative (t : Table) (r : Route) :=
  let z := run t.neg r
  if t.odd then z.oppB else z

def query (t : Table) : Scan → Word
  | .right r => run t.pos r
  | .left r => negative t r
  | .both p q => (run t.pos p).hull (negative t q)

def interpolate (u : Ends) (x y : Word) :=
  acc (Bolt.mul u.p x) u.q y

def pair (v : Duo) (l : Lookup) :=
  let x := query v.base l.route
  let y := query v.dest l.route
  (interpolate l.left x y).hull (interpolate l.right x y)

def value (t : Triple Library) (l : Lookup) (z u : Word) :=
  acc (acc (pair t.base.val l) z (pair t.lat.val l)) u (pair t.axis.val l)

def measure (v : Duo) (l : Lookup) (a b : Edges.PairIndex) (q : Edges.Request) :=
  let x := Edges.fetch v.base a q
  let y := Edges.fetch v.dest b q
  Values.mk ((interpolate l.left x y).hull (interpolate l.right x y)) y

def read (t : Library) (s : Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  let u := measure t.val l s.v₀ s.v₁ q
  let v := measure t.dx l s.x₀ s.x₁ q
  let z := measure t.dxx l s.xx₀ s.xx₁ q
  let c := acc (Edges.fetch t.dc s.c q) l.w u.dest
  let cx := acc (Edges.fetch t.dcx s.cx q) l.w v.dest
  Partials.mk u.mix v.mix z.mix c cx u.dest v.dest

def sample (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  Triple.mk (read t.base s.base l q) (read t.lat s.lat l q) (read t.axis s.axis l q)

def hull (P : Triple Partials) (z u : Word) (f : Partials → Word) :=
  acc (acc (f P.base) z (f P.lat)) u (f P.axis)

def bounds (P : Triple Partials) (z u : Word) :=
  Partials.mk (hull P z u Partials.v) (hull P z u Partials.x) (hull P z u Partials.xx)
    (hull P z u Partials.c) (hull P z u Partials.cx) (hull P z u Partials.w) (hull P z u Partials.wx)

def normal (a : Word) :=
  let v := Word.one.subB (Bolt.mul a a)
  (Word.pack (root (max 0 v.a)) (root v.b + 1)).clamp

def project (A : Anchor) (d : Attitude) :=
  (acc (Bolt.mul d.u A.z) (Bolt.mul d.H A.l) A.y).intersect Word.one.sym

def nearbyX (x r : Word) :=
  x.near ((Bolt.mul r (normal x)).sumB (Bolt.mul r r).half)

def bend2 (d : Locked.Axis) (x xx v w : Word) :=
  let m := acc (Bolt.mul (Bolt.mul xx d.dx) d.dx) x d.ddx
  let n := Bolt.mul (Bolt.mul w d.dz) d.dx
  let k := Bolt.mul v d.ddz
  ((m.sumB n).sumB n).sumB k

def motion (F : Frame) (y p x : Word) :=
  let B := F.B
  let a := B.w.α
  let b := B.w.φ
  let m := normal x
  let w := Bolt.mul B.u B.l
  let q := Bolt.mul B.H B.z
  let r := Bolt.mul B.H B.l
  let c := (w.subB (Bolt.mul q y)).closer m
  let t := (Bolt.mul (Bolt.mul B.H.oppB B.l) p).closer m
  let s := (q.subB (Bolt.mul w y)).closer m
  let aa := Bolt.mul a a
  let i := Locked.Axis.mk (Bolt.mul c a) (Bolt.mul x.oppB aa) (F.dz (true,false)) (Bolt.mul B.z.oppB aa)
  let j := Locked.Axis.mk (Bolt.mul t b) (Word.zero.subB (Bolt.mul (Bolt.mul r y) (Bolt.mul b b)))
    (F.dz (true,true)) Word.zero
  let d := save2 fun v =>
    let k := (false,v)
    let dx := Bolt.mul s (F.v k)
    let ddx := acc (Bolt.mul (F.u k k) B.z) (Bolt.mul (F.h k k) B.l) y
    Sparse.Shift.mk dx ddx (if v then F.dw k else B.w.c) (F.du k) (F.u k k)
  Sparse.Motion.mk ⟨j,i⟩ d (F.w (false,true) (false,true))

def bend (d : Sparse.Shift) (w : Bool) (B : Partials) (P : Partials) :=
  let m := acc (Bolt.mul (Bolt.mul P.xx d.dx) d.dx) P.x d.ddx
  let n := Bolt.mul (acc (Bolt.mul (if w then P.wx else P.cx) d.dp) B.x d.du) d.dx
  let a := Bolt.mul B.v d.ddu
  let b := Bolt.mul (Bolt.mul (if w then B.w else B.c) d.dp) d.du
  ((m.sumB n).sumB n).sumB ((a.sumB b).sumB b)

def tensor (d : Sparse.Motion) (B : Triple Partials) (P : Partials) : Four Word :=
  let f := save2 fun j => bend2 (d.planar.get j) P.x P.xx B.lat.v B.lat.x
  let u := acc (bend d.polar.t true B.axis P) P.w d.ddw
  let v := bend d.polar.f false B.axis P
  ⟨f,⟨u,v⟩⟩

def enclose (F : Frame) (y p x : Word) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let B := sample t s l q
  let V := bounds B F.B.z F.B.u
  let e := tensor d B V
  Enclosure.mk V.v (Sparse.gradient F y p x B V) (diagWith e (Sparse.hessian F y p x B V))

def column (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := project A F.p
  let u := nearbyX x r
  let k := { F.first with route := scan x }
  let l := { F.next with route := scan u }
  let q := Edges.request l.route
  let e := if flag then enclose F y p u (motion F y p u) l q else
    let G := refresh F y p u
    fun t s => Target.envelope G t s l q
  fun t s => Corners.mk (value t k A.z F.p.u) (e t s)

def entries (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => column (U.frames.get a) (K.get a) A R.r z p
  save2 fun b =>
    let t := R.sw.source b
    save2 fun a => C.get a t (J.get b)

def totals (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let x := entries U J K y ny
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
    else Corners.charge v.get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      cache fun k => totals row J K (D.x.get k) (N.get k)

def vertex (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let x := entries U J K y ny
  save4 fun g => save2 fun a => Charges.net g.2 ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word)
    (J : Edges.Store) : Signed r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)

def line {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (I : Input)
    (J : Edges.Store) (b : Bool → Word) (t : Word) :=
  save2 fun i => field D I (b i) t J

end N18.Radial.Fast.ShortProduct.Fused
