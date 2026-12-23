import N18.Radial.ChartLatitudeMeridianSurge2
import N18.Radial.ChartLatitudeMeridianSurf

namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Packing

def stamps : List ℕ → List LanternPack.Stamp
  | x::a::b::xs => ⟨x,a,b⟩ :: stamps xs
  | _ => []

def row (s : String) : SignedPack.Section :=
  let ns := (s.splitOn " ").map (fun s => s.toNat?.getD 0)
  ⟨ns.headD 0, stamps ns.tail⟩

/-- Decode proposals. Each section must still pass the complete coverage and
fee checks at its actual endpoints. -/
def stages (s : String) : List SignedPack.Section := (s.splitOn ";").map row

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Packing
