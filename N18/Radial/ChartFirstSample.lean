import N18.Radial.ChartFirstWalk

namespace N18.Radial.Fast.Refine


abbrev ChargeAt := Anchor → Sizes → Pair → Bool → Corners → Int

def noLoss : ChargeAt := fun _ _ g _ x =>
  (x.v.flip g.2).a - ((x.e.signed g.2).signed false).fine

def signedAt (cost : ChargeAt) (U : RowFrame) (J : Edges.Store) (y : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := U.samples y
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (M.value t A.z) (Edges.bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g => save2 fun a => cost A R.W g a ((x.get g.1).get a)

def signedData {r : Fin 13 → Nat} {c : Nat} (cost : ChargeAt)
    (D : Board r c) (A : Input) (b t : Word) (J : Edges.Store) : Signed r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      cache fun k => signedAt cost row J (D.x.get k)

end N18.Radial.Fast.Refine
