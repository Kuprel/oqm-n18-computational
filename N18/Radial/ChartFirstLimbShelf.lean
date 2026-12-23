import N18.Radial.ChartFirstLimbBid

namespace N18.Radial.Fast.Limb

def swing (G : Geometry) (P : Partials) (v : Vector) (m : Matrix) (i : Pair) :=
  let u := (G.rate P i).prod (v i)
  ((P.v.prod (m i i)).add u).add u

def diagonalAt (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  let d := G.dx i
  let x := ((P.xx.prod d).prod d).add (P.x.prod (G.ddx i i))
  let y := (G.slope B P i).prod d
  let z := (((x.add y).add y).add (swing G B.lat G.dz G.ddz i)).add
    (swing G B.axis G.du G.ddu i)
  z.add (P.w.prod (G.ddw i i))

def snapshot (G : Geometry) (B : Triple Partials) (P : Partials) : Enclosure :=
  let d := save4 (diagonalAt G B P)
  ⟨P.v,G.grad B P,diagWith d (G.hess B P)⟩

def bound (G : Geometry) (A : Triple Library) (P : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) :=
  let B := Edges.sample A P l p
  snapshot G B (B.bounds G.z G.u)

def value (U : RowFrame) (J : Edges.Store) (y : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := U.samples y
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (M.value t A.z) (bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g => Corners.charge (x.get g.1).get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def prices {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      cache fun k => value row J (D.x.get k)

end N18.Radial.Fast.Limb
