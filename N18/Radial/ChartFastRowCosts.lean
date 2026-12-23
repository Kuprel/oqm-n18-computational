import N18.Radial.ChartFastFrame

namespace N18.Radial.Fast


def rowCosts {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool) :
    Field r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      cache fun k => row.actual (D.x.get k)

end N18.Radial.Fast
