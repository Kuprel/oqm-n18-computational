import N18.Radial.ChartMidLaurel
import N18.Radial.ChartMidDiagonalProof
import N18.Radial.ChartMidCanopyProof

namespace N18.Radial.Fast.ShortProduct.Laurel

theorem motion_eq : motion = Radical.motion := by
  funext P F y p x
  simp only [motion,Radical.motion,Square.normal_eq]

theorem stage_eq (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Couplet.Catalog) :
    stage P spread F flag A r y p J =
      ⟨Canopy.stage P spread F flag A r y p J.t,Canopy.stage P spread F flag A r y p J.f⟩ := by
  cases flag <;> simp only [stage,Canopy.stage,Square.normal_eq,motion_eq,
    Bool.false_eq_true,↓reduceIte]

theorem vertex_eq : vertex = Canopy.vertex := by
  funext W U J K y ny
  simp only [vertex,stage_eq,Diagonal.pair_eq,Canopy.vertex]
  rfl

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} :
    field (r:=r) (c:=c) = Trunk.field := by
  rw [← Canopy.field_eq]
  funext D A b t J
  simp only [field,Square.normal_eq,vertex_eq,Canopy.field]

end N18.Radial.Fast.ShortProduct.Laurel
