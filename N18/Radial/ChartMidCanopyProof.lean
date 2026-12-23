import N18.Radial.ChartMidCanopy
import N18.Radial.ChartMidCascadeTensorProof
import N18.Radial.ChartMidStemProof

namespace N18.Radial.Fast.ShortProduct.Canopy

theorem first_eq : first = Trunk.first := by
  funext l x z u
  simp only [first,direct,Stem.value_eq,Trunk.first,Trunk.direct]

theorem stage_eq : stage = Trunk.stage := by
  funext P spread F flag A r y p
  simp only [stage,first_eq,Cascade.tensor_eq,Trunk.stage]

theorem vertex_eq : vertex = Trunk.vertex := by
  funext W U J K y ny
  simp only [vertex,stage_eq,Trunk.vertex]

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} :
    field (r:=r) (c:=c) = Trunk.field := by
  funext D A b t J
  simp only [field,vertex_eq,Trunk.field]

end N18.Radial.Fast.ShortProduct.Canopy
