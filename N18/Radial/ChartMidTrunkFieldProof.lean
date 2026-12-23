import N18.Radial.ChartMidTrunkField
import N18.Radial.ChartMidTrunkProof

namespace N18.Radial.Fast.ShortProduct.Trunk

theorem first_eq : first = Couplet.first := by
  funext l x z u
  simp only [first,direct,locate_eq,Couplet.first,Couplet.direct]

theorem second_eq : second = Shortcuts.second := by
  funext l x
  simp only [second,interval,fork_eq,Shortcuts.second,Shortcuts.interval]

theorem stage_eq : stage = Radical.stage := by
  funext P spread F flag A r y p
  simp only [stage,first_eq,second_eq,Radical.stage]

theorem vertex_eq : vertex = Radical.vertex := by
  funext W U J K y ny
  simp only [vertex,stage_eq,Radical.vertex]

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} :
    field (r:=r) (c:=c) = Radical.field := by
  funext D A b t J
  simp only [field,vertex_eq,Radical.field]

end N18.Radial.Fast.ShortProduct.Trunk
