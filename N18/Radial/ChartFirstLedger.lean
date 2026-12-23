import N18.Radial.ChartFirstRapid

namespace N18.Radial.Fast.ShortProduct.Ledger

def matrix (f : Matrix) : Matrix :=
  at4 (save4 fun i => at4 (save4 (f i)))

def buffer (F : Frame) := { F with h := matrix F.h, u := matrix F.u, w := matrix F.w }

def prepare (U : RowFrame) :=
  { U with frames := save2 fun a => buffer (U.frames.get a) }

/-- All longitude cells in the same row use the same bound on the posted rate. -/
def prepaid (R : Row) :=
  let A := R.L.anchor Word.zero
  save4 fun g =>
    let T := R.sw.rates g
    let E := T.bound A R.W
    ((T.val A).a, Enclosure.mk E.v (at4 (save4 E.g)) (matrix E.h))

def charge (x : Bool → Corners) (s top : Bool) (C : Int × Enclosure) (δ : Int) :=
  let v := Enclosure.bill fun j => (x j).v.flip s
  let d := C.1 - v
  if !top && decide (d ≤ δ) then δ else
  let e := Enclosure.demand fun j => (x j).e.signed s
  if top then v + e.fine else (e.sub C.2).bottom d δ

def shape (F : Frame) (y p x : Word) : Geometry :=
  let B := { F.B with y, p, x }
  ⟨B.c,F.next.w,x,B.z,B.u,B.w.dc,F.dw,at4 (directions B F.v),
    F.dz,F.du,F.w,B.live F.v F.h F.u,B.ddz,F.u⟩

@[inline] def prod (x y : Word) :=
  if x.isZero || y.isZero then Word.zero else Bolt.mul x y

def rate (G : Geometry) (P : Partials) (i : Pair) :=
  (prod P.c (G.dc i)).sumB (prod P.w (G.dw i))

def grad (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  (((prod P.x (G.dx i)).sumB (rate G P i)).sumB (prod B.lat.v (G.dz i))).sumB (prod B.axis.v (G.du i))

def slope (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  (((prod P.cx (G.dc i)).sumB (prod P.wx (G.dw i))).sumB
    (prod B.lat.x (G.dz i))).sumB (prod B.axis.x (G.du i))

def extra (G : Geometry) (P : Partials) (V : Vector) (M : Matrix) (i j : Pair) :=
  ((prod P.v (M i j)).sumB (prod (rate G P i) (V j))).sumB (prod (rate G P j) (V i))

def hess (G : Geometry) (B : Triple Partials) (P : Partials) (i j : Pair) :=
  let x := (prod (prod P.xx (G.dx i)) (G.dx j)).sumB (prod P.x (G.ddx i j))
  let y := (x.sumB (prod (slope G B P i) (G.dx j))).sumB (prod (slope G B P j) (G.dx i))
  let z := (y.sumB (extra G B.lat G.dz G.ddz i j)).sumB (extra G B.axis G.du G.ddu i j)
  z.sumB (prod P.w (G.ddw i j))

def enclose (G : Geometry) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let B := Fused.sample t s l q
  let V := Fused.bounds B G.z G.u
  let e := Fused.tensor d B V
  Enclosure.mk V.v (grad G B V) (diagWith e (hess G B V))

def column (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := Fused.project A F.p
  let u := Fused.nearbyX x r
  let k := { F.first with route := Fused.scan x }
  let l := { F.next with route := Fused.scan u }
  let q := Edges.request l.route
  let G := shape F y p u
  let e := if flag then enclose G (Fused.motion F y p u) l q else
    fun t s => Target.envelope G t s l q
  fun t s => Corners.mk (Fused.value t k A.z F.p.u) (e t s)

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

def totals (U : RowFrame) (J : Edges.Store) (K : Two Bool) (C : Four (Int × Enclosure)) (y ny : Word) :=
  let R := U.R
  let x := entries U J K y ny
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
    else charge v.get g.2 R.top (at4 C g) (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := prepare (f.row top ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      let C := prepaid row.R
      cache fun k => totals row J K C (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.Ledger
