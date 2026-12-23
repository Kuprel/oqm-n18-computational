import N18.Radial.ChartFirstPayRows

namespace N18.Radial.Fast.PriceRows.Layout

/-- Combine the six co-longitudinal weights before multiplying by their common price. -/
@[inline] def sum (a b : Int) (D : Cache 22 Int) (w : Weights) :=
  up (a * D.get w.first + b * D.get w.second) Word.unit

def point (d : Guide) (w : Weights) :=
  let a := fold6 w.low
  let b := fold6 w.high
  let s := PackedCost.times w.weight (max 0 (sum a b d.price w - w.nominal.a))
  let z := PackedCost.times w.weight (sum a b d.corner w)
  Site.mk w s z

def weights (z : Latitude) (y : Direction) (g : Pair) :=
  let p := at4 z.group g
  let l := keep6 fun i => PackedCost.times p.left (from6 y.az i)
  let r := keep6 fun i => PackedCost.times p.right (from6 y.az i)
  Weights.mk p.first p.second (from6 l) (from6 r) (max 1 (up (z.total*65536) y.divisor)) p.nominal

def slice {c : Nat} (d : Guide) (z : Latitude) (y : Cache c Direction) : Slice c :=
  ⟨z.z,z.l,cache fun j => save4 fun g => point d (weights z (y.get j) g)⟩

def setup {r : Fin 13 → Nat} {c : Nat} (d : Guide)
    (z : (i : Fin 13) → Fin (r i) → Latitude) (y : Fin c → Direction) : Board r c :=
  let a := cache y
  ⟨cache (fun k => (a.get k).y), keep fun i => cache fun j => slice d (z i j) a⟩

end N18.Radial.Fast.PriceRows.Layout
