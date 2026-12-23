import N18.Radial.ChartMidPitch
import N18.Radial.ChartMidRadicalProof

namespace N18.Radial.Fast.ShortProduct.Radical

theorem motion_eq : motion = ByRow.motion := by
  funext P F y p x
  simp only [motion,ByRow.motion,normal_eq,closer_eq]

theorem stage_eq : stage = Couplet.stage := by
  funext P spread F flag A r y p
  simp only [stage,Couplet.stage,normal_eq,near_eq,motion_eq]

theorem vertex_eq : vertex = Couplet.vertex := by
  funext W U J K y ny
  simp only [vertex,Couplet.vertex,stage_eq,near_eq,pair,net_eq]
  rfl

theorem field_cast {r : Fin 13 → ℕ} {c : ℕ} :
    field (r:=r) (c:=c) = Couplet.field := by
  funext D A b t J
  simp only [field,Couplet.field,normal_eq,vertex_eq]

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) :
    field D A b t (Couplet.prepare J) = Joint.field D A b t J := by
  rw [field_cast,Couplet.field_eq]

end N18.Radial.Fast.ShortProduct.Radical
